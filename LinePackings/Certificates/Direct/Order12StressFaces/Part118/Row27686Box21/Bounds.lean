module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_21_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (207666960161307, 207851678114774)))).map Grid.toRows)
def box27686_21_start : Option (Grid 12) := box27686_21_startRows.map Grid.ofRows
theorem box27686_21_start_eq : (some (angleStart row27686Pattern row27686Cuts (207666960161307, 207851678114774))) = box27686_21_start := by decide +kernel

def box27686_21_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_start.bind (run row27686Orientation.signs 2 0x43909140))).map Grid.toRows)
def box27686_21_gram0_run0 : Option (Grid 12) := box27686_21_gram0_run0Rows.map Grid.ofRows
theorem box27686_21_gram0_run0_eq : (box27686_21_start.bind (run row27686Orientation.signs 2 0x43909140)) = box27686_21_gram0_run0 := by decide +kernel

theorem box27686_21_gram0_run : box27686_21_start.bind (run row27686Orientation.signs 2 0x43909140) = box27686_21_gram0_run0 :=
  box27686_21_gram0_run0_eq

def box27686_21_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram0_run0 0 0 3 7 (18004473245913) false).map Grid.toRows)
def box27686_21_gram0_left : Option (Grid 12) := box27686_21_gram0_leftRows.map Grid.ofRows
theorem box27686_21_gram0_left_eq : splitChild? row27686Orientation.signs box27686_21_gram0_run0 0 0 3 7 (18004473245913) false = box27686_21_gram0_left := by decide +kernel

def box27686_21_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram0_run0 0 0 3 7 (18004473245913) true).map Grid.toRows)
def box27686_21_gram0_right : Option (Grid 12) := box27686_21_gram0_rightRows.map Grid.ofRows
theorem box27686_21_gram0_right_eq : splitChild? row27686Orientation.signs box27686_21_gram0_run0 0 0 3 7 (18004473245913) true = box27686_21_gram0_right := by decide +kernel

theorem box27686_21_gram1_run : box27686_21_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram0_left

def box27686_21_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram0_left 0 0 3 7 (-76919129188517) false).map Grid.toRows)
def box27686_21_gram1_left : Option (Grid 12) := box27686_21_gram1_leftRows.map Grid.ofRows
theorem box27686_21_gram1_left_eq : splitChild? row27686Orientation.signs box27686_21_gram0_left 0 0 3 7 (-76919129188517) false = box27686_21_gram1_left := by decide +kernel

def box27686_21_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram0_left 0 0 3 7 (-76919129188517) true).map Grid.toRows)
def box27686_21_gram1_right : Option (Grid 12) := box27686_21_gram1_rightRows.map Grid.ofRows
theorem box27686_21_gram1_right_eq : splitChild? row27686Orientation.signs box27686_21_gram0_left 0 0 3 7 (-76919129188517) true = box27686_21_gram1_right := by decide +kernel

theorem box27686_21_gram29_run : box27686_21_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1_right

def box27686_21_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1_right 0 0 1 7 (-116401140153567) false).map Grid.toRows)
def box27686_21_gram29_left : Option (Grid 12) := box27686_21_gram29_leftRows.map Grid.ofRows
theorem box27686_21_gram29_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1_right 0 0 1 7 (-116401140153567) false = box27686_21_gram29_left := by decide +kernel

def box27686_21_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1_right 0 0 1 7 (-116401140153567) true).map Grid.toRows)
def box27686_21_gram29_right : Option (Grid 12) := box27686_21_gram29_rightRows.map Grid.ofRows
theorem box27686_21_gram29_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1_right 0 0 1 7 (-116401140153567) true = box27686_21_gram29_right := by decide +kernel

def box27686_21_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram29_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
def box27686_21_gram30_run0 : Option (Grid 12) := box27686_21_gram30_run0Rows.map Grid.ofRows
theorem box27686_21_gram30_run0_eq : (box27686_21_gram29_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_21_gram30_run0 := by decide +kernel

theorem box27686_21_gram30_run : box27686_21_gram29_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_21_gram30_run0 :=
  box27686_21_gram30_run0_eq

def box27686_21_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram30_run0 0 0 1 10 (116401140153567) false).map Grid.toRows)
def box27686_21_gram30_left : Option (Grid 12) := box27686_21_gram30_leftRows.map Grid.ofRows
theorem box27686_21_gram30_left_eq : splitChild? row27686Orientation.signs box27686_21_gram30_run0 0 0 1 10 (116401140153567) false = box27686_21_gram30_left := by decide +kernel

def box27686_21_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram30_run0 0 0 1 10 (116401140153567) true).map Grid.toRows)
def box27686_21_gram30_right : Option (Grid 12) := box27686_21_gram30_rightRows.map Grid.ofRows
theorem box27686_21_gram30_right_eq : splitChild? row27686Orientation.signs box27686_21_gram30_run0 0 0 1 10 (116401140153567) true = box27686_21_gram30_right := by decide +kernel

theorem box27686_21_gram106_run : box27686_21_gram30_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram30_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram30_right

def box27686_21_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram30_right 0 0 3 7 (-29457327971302) false).map Grid.toRows)
def box27686_21_gram106_left : Option (Grid 12) := box27686_21_gram106_leftRows.map Grid.ofRows
theorem box27686_21_gram106_left_eq : splitChild? row27686Orientation.signs box27686_21_gram30_right 0 0 3 7 (-29457327971302) false = box27686_21_gram106_left := by decide +kernel

def box27686_21_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram30_right 0 0 3 7 (-29457327971302) true).map Grid.toRows)
def box27686_21_gram106_right : Option (Grid 12) := box27686_21_gram106_rightRows.map Grid.ofRows
theorem box27686_21_gram106_right_eq : splitChild? row27686Orientation.signs box27686_21_gram30_right 0 0 3 7 (-29457327971302) true = box27686_21_gram106_right := by decide +kernel

theorem box27686_21_gram140_run : box27686_21_gram106_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram106_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram106_right

def box27686_21_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram106_right 0 0 1 7 (-162126409134171) false).map Grid.toRows)
def box27686_21_gram140_left : Option (Grid 12) := box27686_21_gram140_leftRows.map Grid.ofRows
theorem box27686_21_gram140_left_eq : splitChild? row27686Orientation.signs box27686_21_gram106_right 0 0 1 7 (-162126409134171) false = box27686_21_gram140_left := by decide +kernel

def box27686_21_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram106_right 0 0 1 7 (-162126409134171) true).map Grid.toRows)
def box27686_21_gram140_right : Option (Grid 12) := box27686_21_gram140_rightRows.map Grid.ofRows
theorem box27686_21_gram140_right_eq : splitChild? row27686Orientation.signs box27686_21_gram106_right 0 0 1 7 (-162126409134171) true = box27686_21_gram140_right := by decide +kernel

theorem box27686_21_gram146_run : box27686_21_gram140_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram140_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram140_right

def box27686_21_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram140_right 0 0 1 10 (162126409134170) false).map Grid.toRows)
def box27686_21_gram146_left : Option (Grid 12) := box27686_21_gram146_leftRows.map Grid.ofRows
theorem box27686_21_gram146_left_eq : splitChild? row27686Orientation.signs box27686_21_gram140_right 0 0 1 10 (162126409134170) false = box27686_21_gram146_left := by decide +kernel

def box27686_21_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram140_right 0 0 1 10 (162126409134170) true).map Grid.toRows)
def box27686_21_gram146_right : Option (Grid 12) := box27686_21_gram146_rightRows.map Grid.ofRows
theorem box27686_21_gram146_right_eq : splitChild? row27686Orientation.signs box27686_21_gram140_right 0 0 1 10 (162126409134170) true = box27686_21_gram146_right := by decide +kernel

def box27686_21_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram146_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_21_gram147_run0 : Option (Grid 12) := box27686_21_gram147_run0Rows.map Grid.ofRows
theorem box27686_21_gram147_run0_eq : (box27686_21_gram146_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_21_gram147_run0 := by decide +kernel

theorem box27686_21_gram147_run : box27686_21_gram146_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_21_gram147_run0 :=
  box27686_21_gram147_run0_eq

def box27686_21_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram147_run0 0 0 3 7 (-5726427362695) false).map Grid.toRows)
def box27686_21_gram147_left : Option (Grid 12) := box27686_21_gram147_leftRows.map Grid.ofRows
theorem box27686_21_gram147_left_eq : splitChild? row27686Orientation.signs box27686_21_gram147_run0 0 0 3 7 (-5726427362695) false = box27686_21_gram147_left := by decide +kernel

def box27686_21_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram147_run0 0 0 3 7 (-5726427362695) true).map Grid.toRows)
def box27686_21_gram147_right : Option (Grid 12) := box27686_21_gram147_rightRows.map Grid.ofRows
theorem box27686_21_gram147_right_eq : splitChild? row27686Orientation.signs box27686_21_gram147_run0 0 0 3 7 (-5726427362695) true = box27686_21_gram147_right := by decide +kernel

theorem box27686_21_gram237_run : box27686_21_gram29_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram29_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram29_right

def box27686_21_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram29_right 0 0 1 10 (116401140153567) false).map Grid.toRows)
def box27686_21_gram237_left : Option (Grid 12) := box27686_21_gram237_leftRows.map Grid.ofRows
theorem box27686_21_gram237_left_eq : splitChild? row27686Orientation.signs box27686_21_gram29_right 0 0 1 10 (116401140153567) false = box27686_21_gram237_left := by decide +kernel

def box27686_21_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram29_right 0 0 1 10 (116401140153567) true).map Grid.toRows)
def box27686_21_gram237_right : Option (Grid 12) := box27686_21_gram237_rightRows.map Grid.ofRows
theorem box27686_21_gram237_right_eq : splitChild? row27686Orientation.signs box27686_21_gram29_right 0 0 1 10 (116401140153567) true = box27686_21_gram237_right := by decide +kernel

theorem box27686_21_gram238_run : box27686_21_gram237_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram237_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram237_left

def box27686_21_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram237_left 0 0 3 7 (-29457327971302) false).map Grid.toRows)
def box27686_21_gram238_left : Option (Grid 12) := box27686_21_gram238_leftRows.map Grid.ofRows
theorem box27686_21_gram238_left_eq : splitChild? row27686Orientation.signs box27686_21_gram237_left 0 0 3 7 (-29457327971302) false = box27686_21_gram238_left := by decide +kernel

def box27686_21_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram237_left 0 0 3 7 (-29457327971302) true).map Grid.toRows)
def box27686_21_gram238_right : Option (Grid 12) := box27686_21_gram238_rightRows.map Grid.ofRows
theorem box27686_21_gram238_right_eq : splitChild? row27686Orientation.signs box27686_21_gram237_left 0 0 3 7 (-29457327971302) true = box27686_21_gram238_right := by decide +kernel

theorem box27686_21_gram274_run : box27686_21_gram238_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram238_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram238_right

def box27686_21_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram238_right 0 0 1 7 (-70675871172964) false).map Grid.toRows)
def box27686_21_gram274_left : Option (Grid 12) := box27686_21_gram274_leftRows.map Grid.ofRows
theorem box27686_21_gram274_left_eq : splitChild? row27686Orientation.signs box27686_21_gram238_right 0 0 1 7 (-70675871172964) false = box27686_21_gram274_left := by decide +kernel

def box27686_21_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram238_right 0 0 1 7 (-70675871172964) true).map Grid.toRows)
def box27686_21_gram274_right : Option (Grid 12) := box27686_21_gram274_rightRows.map Grid.ofRows
theorem box27686_21_gram274_right_eq : splitChild? row27686Orientation.signs box27686_21_gram238_right 0 0 1 7 (-70675871172964) true = box27686_21_gram274_right := by decide +kernel

theorem box27686_21_gram275_run : box27686_21_gram274_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram274_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram274_left

def box27686_21_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram274_left 0 0 1 10 (70675871172963) false).map Grid.toRows)
def box27686_21_gram275_left : Option (Grid 12) := box27686_21_gram275_leftRows.map Grid.ofRows
theorem box27686_21_gram275_left_eq : splitChild? row27686Orientation.signs box27686_21_gram274_left 0 0 1 10 (70675871172963) false = box27686_21_gram275_left := by decide +kernel

def box27686_21_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram274_left 0 0 1 10 (70675871172963) true).map Grid.toRows)
def box27686_21_gram275_right : Option (Grid 12) := box27686_21_gram275_rightRows.map Grid.ofRows
theorem box27686_21_gram275_right_eq : splitChild? row27686Orientation.signs box27686_21_gram274_left 0 0 1 10 (70675871172963) true = box27686_21_gram275_right := by decide +kernel

theorem box27686_21_gram291_run : box27686_21_gram275_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram275_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram275_right

def box27686_21_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram275_right 0 0 3 7 (-5726427362695) false).map Grid.toRows)
def box27686_21_gram291_left : Option (Grid 12) := box27686_21_gram291_leftRows.map Grid.ofRows
theorem box27686_21_gram291_left_eq : splitChild? row27686Orientation.signs box27686_21_gram275_right 0 0 3 7 (-5726427362695) false = box27686_21_gram291_left := by decide +kernel

def box27686_21_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram275_right 0 0 3 7 (-5726427362695) true).map Grid.toRows)
def box27686_21_gram291_right : Option (Grid 12) := box27686_21_gram291_rightRows.map Grid.ofRows
theorem box27686_21_gram291_right_eq : splitChild? row27686Orientation.signs box27686_21_gram275_right 0 0 3 7 (-5726427362695) true = box27686_21_gram291_right := by decide +kernel

def box27686_21_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram274_right.bind (run row27686Orientation.signs 3 0x327070327031))).map Grid.toRows)
def box27686_21_gram328_run0 : Option (Grid 12) := box27686_21_gram328_run0Rows.map Grid.ofRows
theorem box27686_21_gram328_run0_eq : (box27686_21_gram274_right.bind (run row27686Orientation.signs 3 0x327070327031)) = box27686_21_gram328_run0 := by decide +kernel

theorem box27686_21_gram328_run : box27686_21_gram274_right.bind (run row27686Orientation.signs 3 0x327070327031) = box27686_21_gram328_run0 :=
  box27686_21_gram328_run0_eq

def box27686_21_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram328_run0 0 0 1 10 (70675871172963) false).map Grid.toRows)
def box27686_21_gram328_left : Option (Grid 12) := box27686_21_gram328_leftRows.map Grid.ofRows
theorem box27686_21_gram328_left_eq : splitChild? row27686Orientation.signs box27686_21_gram328_run0 0 0 1 10 (70675871172963) false = box27686_21_gram328_left := by decide +kernel

def box27686_21_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram328_run0 0 0 1 10 (70675871172963) true).map Grid.toRows)
def box27686_21_gram328_right : Option (Grid 12) := box27686_21_gram328_rightRows.map Grid.ofRows
theorem box27686_21_gram328_right_eq : splitChild? row27686Orientation.signs box27686_21_gram328_run0 0 0 1 10 (70675871172963) true = box27686_21_gram328_right := by decide +kernel

theorem box27686_21_gram342_run : box27686_21_gram328_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram328_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram328_right

def box27686_21_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram328_right 0 0 3 7 (-5726427362695) false).map Grid.toRows)
def box27686_21_gram342_left : Option (Grid 12) := box27686_21_gram342_leftRows.map Grid.ofRows
theorem box27686_21_gram342_left_eq : splitChild? row27686Orientation.signs box27686_21_gram328_right 0 0 3 7 (-5726427362695) false = box27686_21_gram342_left := by decide +kernel

def box27686_21_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram328_right 0 0 3 7 (-5726427362695) true).map Grid.toRows)
def box27686_21_gram342_right : Option (Grid 12) := box27686_21_gram342_rightRows.map Grid.ofRows
theorem box27686_21_gram342_right_eq : splitChild? row27686Orientation.signs box27686_21_gram328_right 0 0 3 7 (-5726427362695) true = box27686_21_gram342_right := by decide +kernel

theorem box27686_21_gram369_run : box27686_21_gram237_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram237_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram237_right

def box27686_21_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram237_right 0 0 3 7 (-29457327971302) false).map Grid.toRows)
def box27686_21_gram369_left : Option (Grid 12) := box27686_21_gram369_leftRows.map Grid.ofRows
theorem box27686_21_gram369_left_eq : splitChild? row27686Orientation.signs box27686_21_gram237_right 0 0 3 7 (-29457327971302) false = box27686_21_gram369_left := by decide +kernel

def box27686_21_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram237_right 0 0 3 7 (-29457327971302) true).map Grid.toRows)
def box27686_21_gram369_right : Option (Grid 12) := box27686_21_gram369_rightRows.map Grid.ofRows
theorem box27686_21_gram369_right_eq : splitChild? row27686Orientation.signs box27686_21_gram237_right 0 0 3 7 (-29457327971302) true = box27686_21_gram369_right := by decide +kernel

theorem box27686_21_gram391_run : box27686_21_gram369_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram369_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram369_right

def box27686_21_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram369_right 0 0 1 7 (-70675871172964) false).map Grid.toRows)
def box27686_21_gram391_left : Option (Grid 12) := box27686_21_gram391_leftRows.map Grid.ofRows
theorem box27686_21_gram391_left_eq : splitChild? row27686Orientation.signs box27686_21_gram369_right 0 0 1 7 (-70675871172964) false = box27686_21_gram391_left := by decide +kernel

def box27686_21_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram369_right 0 0 1 7 (-70675871172964) true).map Grid.toRows)
def box27686_21_gram391_right : Option (Grid 12) := box27686_21_gram391_rightRows.map Grid.ofRows
theorem box27686_21_gram391_right_eq : splitChild? row27686Orientation.signs box27686_21_gram369_right 0 0 1 7 (-70675871172964) true = box27686_21_gram391_right := by decide +kernel

theorem box27686_21_gram392_run : box27686_21_gram391_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram391_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram391_left

def box27686_21_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram391_left 0 0 1 10 (162126409134170) false).map Grid.toRows)
def box27686_21_gram392_left : Option (Grid 12) := box27686_21_gram392_leftRows.map Grid.ofRows
theorem box27686_21_gram392_left_eq : splitChild? row27686Orientation.signs box27686_21_gram391_left 0 0 1 10 (162126409134170) false = box27686_21_gram392_left := by decide +kernel

def box27686_21_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram391_left 0 0 1 10 (162126409134170) true).map Grid.toRows)
def box27686_21_gram392_right : Option (Grid 12) := box27686_21_gram392_rightRows.map Grid.ofRows
theorem box27686_21_gram392_right_eq : splitChild? row27686Orientation.signs box27686_21_gram391_left 0 0 1 10 (162126409134170) true = box27686_21_gram392_right := by decide +kernel

def box27686_21_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram392_left.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
def box27686_21_gram393_run0 : Option (Grid 12) := box27686_21_gram393_run0Rows.map Grid.ofRows
theorem box27686_21_gram393_run0_eq : (box27686_21_gram392_left.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_21_gram393_run0 := by decide +kernel

theorem box27686_21_gram393_run : box27686_21_gram392_left.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_21_gram393_run0 :=
  box27686_21_gram393_run0_eq

def box27686_21_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram393_run0 0 0 3 7 (-5726427362695) false).map Grid.toRows)
def box27686_21_gram393_left : Option (Grid 12) := box27686_21_gram393_leftRows.map Grid.ofRows
theorem box27686_21_gram393_left_eq : splitChild? row27686Orientation.signs box27686_21_gram393_run0 0 0 3 7 (-5726427362695) false = box27686_21_gram393_left := by decide +kernel

def box27686_21_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram393_run0 0 0 3 7 (-5726427362695) true).map Grid.toRows)
def box27686_21_gram393_right : Option (Grid 12) := box27686_21_gram393_rightRows.map Grid.ofRows
theorem box27686_21_gram393_right_eq : splitChild? row27686Orientation.signs box27686_21_gram393_run0 0 0 3 7 (-5726427362695) true = box27686_21_gram393_right := by decide +kernel

def box27686_21_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram393_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
def box27686_21_gram394_run0 : Option (Grid 12) := box27686_21_gram394_run0Rows.map Grid.ofRows
theorem box27686_21_gram394_run0_eq : (box27686_21_gram393_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_21_gram394_run0 := by decide +kernel

theorem box27686_21_gram394_run : box27686_21_gram393_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_21_gram394_run0 :=
  box27686_21_gram394_run0_eq

def box27686_21_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram394_run0 0 0 1 7 (-93538505663266) false).map Grid.toRows)
def box27686_21_gram394_left : Option (Grid 12) := box27686_21_gram394_leftRows.map Grid.ofRows
theorem box27686_21_gram394_left_eq : splitChild? row27686Orientation.signs box27686_21_gram394_run0 0 0 1 7 (-93538505663266) false = box27686_21_gram394_left := by decide +kernel

def box27686_21_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram394_run0 0 0 1 7 (-93538505663266) true).map Grid.toRows)
def box27686_21_gram394_right : Option (Grid 12) := box27686_21_gram394_rightRows.map Grid.ofRows
theorem box27686_21_gram394_right_eq : splitChild? row27686Orientation.signs box27686_21_gram394_run0 0 0 1 7 (-93538505663266) true = box27686_21_gram394_right := by decide +kernel

def box27686_21_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram394_left.bind (run row27686Orientation.signs 7 0x9140a941954140319143a4714371))).map Grid.toRows)
def box27686_21_gram395_run0 : Option (Grid 12) := box27686_21_gram395_run0Rows.map Grid.ofRows
theorem box27686_21_gram395_run0_eq : (box27686_21_gram394_left.bind (run row27686Orientation.signs 7 0x9140a941954140319143a4714371)) = box27686_21_gram395_run0 := by decide +kernel

theorem box27686_21_gram395_run : box27686_21_gram394_left.bind (run row27686Orientation.signs 7 0x9140a941954140319143a4714371) = box27686_21_gram395_run0 :=
  box27686_21_gram395_run0_eq

def box27686_21_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram395_run0 0 0 1 10 (139263774643868) false).map Grid.toRows)
def box27686_21_gram395_left : Option (Grid 12) := box27686_21_gram395_leftRows.map Grid.ofRows
theorem box27686_21_gram395_left_eq : splitChild? row27686Orientation.signs box27686_21_gram395_run0 0 0 1 10 (139263774643868) false = box27686_21_gram395_left := by decide +kernel

def box27686_21_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram395_run0 0 0 1 10 (139263774643868) true).map Grid.toRows)
def box27686_21_gram395_right : Option (Grid 12) := box27686_21_gram395_rightRows.map Grid.ofRows
theorem box27686_21_gram395_right_eq : splitChild? row27686Orientation.signs box27686_21_gram395_run0 0 0 1 10 (139263774643868) true = box27686_21_gram395_right := by decide +kernel

theorem box27686_21_gram415_run : box27686_21_gram395_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram395_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram395_right

def box27686_21_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram395_right 0 0 3 7 (-17591877666999) false).map Grid.toRows)
def box27686_21_gram415_left : Option (Grid 12) := box27686_21_gram415_leftRows.map Grid.ofRows
theorem box27686_21_gram415_left_eq : splitChild? row27686Orientation.signs box27686_21_gram395_right 0 0 3 7 (-17591877666999) false = box27686_21_gram415_left := by decide +kernel

def box27686_21_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram395_right 0 0 3 7 (-17591877666999) true).map Grid.toRows)
def box27686_21_gram415_right : Option (Grid 12) := box27686_21_gram415_rightRows.map Grid.ofRows
theorem box27686_21_gram415_right_eq : splitChild? row27686Orientation.signs box27686_21_gram395_right 0 0 3 7 (-17591877666999) true = box27686_21_gram415_right := by decide +kernel

def box27686_21_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram394_right.bind (run row27686Orientation.signs 9 0x9541a9319230914343713270437575a17031))).map Grid.toRows)
def box27686_21_gram440_run0 : Option (Grid 12) := box27686_21_gram440_run0Rows.map Grid.ofRows
theorem box27686_21_gram440_run0_eq : (box27686_21_gram394_right.bind (run row27686Orientation.signs 9 0x9541a9319230914343713270437575a17031)) = box27686_21_gram440_run0 := by decide +kernel

theorem box27686_21_gram440_run : box27686_21_gram394_right.bind (run row27686Orientation.signs 9 0x9541a9319230914343713270437575a17031) = box27686_21_gram440_run0 :=
  box27686_21_gram440_run0_eq

def box27686_21_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram440_run0 0 0 1 10 (139263774643868) false).map Grid.toRows)
def box27686_21_gram440_left : Option (Grid 12) := box27686_21_gram440_leftRows.map Grid.ofRows
theorem box27686_21_gram440_left_eq : splitChild? row27686Orientation.signs box27686_21_gram440_run0 0 0 1 10 (139263774643868) false = box27686_21_gram440_left := by decide +kernel

def box27686_21_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram440_run0 0 0 1 10 (139263774643868) true).map Grid.toRows)
def box27686_21_gram440_right : Option (Grid 12) := box27686_21_gram440_rightRows.map Grid.ofRows
theorem box27686_21_gram440_right_eq : splitChild? row27686Orientation.signs box27686_21_gram440_run0 0 0 1 10 (139263774643868) true = box27686_21_gram440_right := by decide +kernel

def box27686_21_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram440_left.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
def box27686_21_gram441_run0 : Option (Grid 12) := box27686_21_gram441_run0Rows.map Grid.ofRows
theorem box27686_21_gram441_run0_eq : (box27686_21_gram440_left.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_21_gram441_run0 := by decide +kernel

theorem box27686_21_gram441_run : box27686_21_gram440_left.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_21_gram441_run0 :=
  box27686_21_gram441_run0_eq

def box27686_21_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram441_run0 0 0 3 7 (-17591877666999) false).map Grid.toRows)
def box27686_21_gram441_left : Option (Grid 12) := box27686_21_gram441_leftRows.map Grid.ofRows
theorem box27686_21_gram441_left_eq : splitChild? row27686Orientation.signs box27686_21_gram441_run0 0 0 3 7 (-17591877666999) false = box27686_21_gram441_left := by decide +kernel

def box27686_21_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram441_run0 0 0 3 7 (-17591877666999) true).map Grid.toRows)
def box27686_21_gram441_right : Option (Grid 12) := box27686_21_gram441_rightRows.map Grid.ofRows
theorem box27686_21_gram441_right_eq : splitChild? row27686Orientation.signs box27686_21_gram441_run0 0 0 3 7 (-17591877666999) true = box27686_21_gram441_right := by decide +kernel

theorem box27686_21_gram483_run : box27686_21_gram393_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram393_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram393_right

def box27686_21_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram393_right 0 0 1 7 (-93538505663266) false).map Grid.toRows)
def box27686_21_gram483_left : Option (Grid 12) := box27686_21_gram483_leftRows.map Grid.ofRows
theorem box27686_21_gram483_left_eq : splitChild? row27686Orientation.signs box27686_21_gram393_right 0 0 1 7 (-93538505663266) false = box27686_21_gram483_left := by decide +kernel

def box27686_21_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram393_right 0 0 1 7 (-93538505663266) true).map Grid.toRows)
def box27686_21_gram483_right : Option (Grid 12) := box27686_21_gram483_rightRows.map Grid.ofRows
theorem box27686_21_gram483_right_eq : splitChild? row27686Orientation.signs box27686_21_gram393_right 0 0 1 7 (-93538505663266) true = box27686_21_gram483_right := by decide +kernel

def box27686_21_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram483_left.bind (run row27686Orientation.signs 7 0x9230a941954132704375a4715471))).map Grid.toRows)
def box27686_21_gram484_run0 : Option (Grid 12) := box27686_21_gram484_run0Rows.map Grid.ofRows
theorem box27686_21_gram484_run0_eq : (box27686_21_gram483_left.bind (run row27686Orientation.signs 7 0x9230a941954132704375a4715471)) = box27686_21_gram484_run0 := by decide +kernel

theorem box27686_21_gram484_run : box27686_21_gram483_left.bind (run row27686Orientation.signs 7 0x9230a941954132704375a4715471) = box27686_21_gram484_run0 :=
  box27686_21_gram484_run0_eq

def box27686_21_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram484_run0 0 0 1 10 (139263774643868) false).map Grid.toRows)
def box27686_21_gram484_left : Option (Grid 12) := box27686_21_gram484_leftRows.map Grid.ofRows
theorem box27686_21_gram484_left_eq : splitChild? row27686Orientation.signs box27686_21_gram484_run0 0 0 1 10 (139263774643868) false = box27686_21_gram484_left := by decide +kernel

def box27686_21_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram484_run0 0 0 1 10 (139263774643868) true).map Grid.toRows)
def box27686_21_gram484_right : Option (Grid 12) := box27686_21_gram484_rightRows.map Grid.ofRows
theorem box27686_21_gram484_right_eq : splitChild? row27686Orientation.signs box27686_21_gram484_run0 0 0 1 10 (139263774643868) true = box27686_21_gram484_right := by decide +kernel

theorem box27686_21_gram502_run : box27686_21_gram484_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram484_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram484_right

def box27686_21_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram484_right 0 0 3 7 (6139022941609) false).map Grid.toRows)
def box27686_21_gram502_left : Option (Grid 12) := box27686_21_gram502_leftRows.map Grid.ofRows
theorem box27686_21_gram502_left_eq : splitChild? row27686Orientation.signs box27686_21_gram484_right 0 0 3 7 (6139022941609) false = box27686_21_gram502_left := by decide +kernel

def box27686_21_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram484_right 0 0 3 7 (6139022941609) true).map Grid.toRows)
def box27686_21_gram502_right : Option (Grid 12) := box27686_21_gram502_rightRows.map Grid.ofRows
theorem box27686_21_gram502_right_eq : splitChild? row27686Orientation.signs box27686_21_gram484_right 0 0 3 7 (6139022941609) true = box27686_21_gram502_right := by decide +kernel

def box27686_21_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram483_right.bind (run row27686Orientation.signs 7 0x923095413270437575a1a4715471))).map Grid.toRows)
def box27686_21_gram531_run0 : Option (Grid 12) := box27686_21_gram531_run0Rows.map Grid.ofRows
theorem box27686_21_gram531_run0_eq : (box27686_21_gram483_right.bind (run row27686Orientation.signs 7 0x923095413270437575a1a4715471)) = box27686_21_gram531_run0 := by decide +kernel

theorem box27686_21_gram531_run : box27686_21_gram483_right.bind (run row27686Orientation.signs 7 0x923095413270437575a1a4715471) = box27686_21_gram531_run0 :=
  box27686_21_gram531_run0_eq

def box27686_21_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram531_run0 0 0 1 10 (139263774643868) false).map Grid.toRows)
def box27686_21_gram531_left : Option (Grid 12) := box27686_21_gram531_leftRows.map Grid.ofRows
theorem box27686_21_gram531_left_eq : splitChild? row27686Orientation.signs box27686_21_gram531_run0 0 0 1 10 (139263774643868) false = box27686_21_gram531_left := by decide +kernel

def box27686_21_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram531_run0 0 0 1 10 (139263774643868) true).map Grid.toRows)
def box27686_21_gram531_right : Option (Grid 12) := box27686_21_gram531_rightRows.map Grid.ofRows
theorem box27686_21_gram531_right_eq : splitChild? row27686Orientation.signs box27686_21_gram531_run0 0 0 1 10 (139263774643868) true = box27686_21_gram531_right := by decide +kernel

def box27686_21_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram531_left.bind (run row27686Orientation.signs 1 0xa941))).map Grid.toRows)
def box27686_21_gram532_run0 : Option (Grid 12) := box27686_21_gram532_run0Rows.map Grid.ofRows
theorem box27686_21_gram532_run0_eq : (box27686_21_gram531_left.bind (run row27686Orientation.signs 1 0xa941)) = box27686_21_gram532_run0 := by decide +kernel

theorem box27686_21_gram532_run : box27686_21_gram531_left.bind (run row27686Orientation.signs 1 0xa941) = box27686_21_gram532_run0 :=
  box27686_21_gram532_run0_eq

def box27686_21_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram532_run0 0 0 3 7 (6139022941609) false).map Grid.toRows)
def box27686_21_gram532_left : Option (Grid 12) := box27686_21_gram532_leftRows.map Grid.ofRows
theorem box27686_21_gram532_left_eq : splitChild? row27686Orientation.signs box27686_21_gram532_run0 0 0 3 7 (6139022941609) false = box27686_21_gram532_left := by decide +kernel

def box27686_21_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram532_run0 0 0 3 7 (6139022941609) true).map Grid.toRows)
def box27686_21_gram532_right : Option (Grid 12) := box27686_21_gram532_rightRows.map Grid.ofRows
theorem box27686_21_gram532_right_eq : splitChild? row27686Orientation.signs box27686_21_gram532_run0 0 0 3 7 (6139022941609) true = box27686_21_gram532_right := by decide +kernel

def box27686_21_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram531_right.bind (run row27686Orientation.signs 3 0x87a1a471a931))).map Grid.toRows)
def box27686_21_gram555_run0 : Option (Grid 12) := box27686_21_gram555_run0Rows.map Grid.ofRows
theorem box27686_21_gram555_run0_eq : (box27686_21_gram531_right.bind (run row27686Orientation.signs 3 0x87a1a471a931)) = box27686_21_gram555_run0 := by decide +kernel

theorem box27686_21_gram555_run : box27686_21_gram531_right.bind (run row27686Orientation.signs 3 0x87a1a471a931) = box27686_21_gram555_run0 :=
  box27686_21_gram555_run0_eq

def box27686_21_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram555_run0 0 0 3 7 (6139022941609) false).map Grid.toRows)
def box27686_21_gram555_left : Option (Grid 12) := box27686_21_gram555_leftRows.map Grid.ofRows
theorem box27686_21_gram555_left_eq : splitChild? row27686Orientation.signs box27686_21_gram555_run0 0 0 3 7 (6139022941609) false = box27686_21_gram555_left := by decide +kernel

def box27686_21_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram555_run0 0 0 3 7 (6139022941609) true).map Grid.toRows)
def box27686_21_gram555_right : Option (Grid 12) := box27686_21_gram555_rightRows.map Grid.ofRows
theorem box27686_21_gram555_right_eq : splitChild? row27686Orientation.signs box27686_21_gram555_run0 0 0 3 7 (6139022941609) true = box27686_21_gram555_right := by decide +kernel

def box27686_21_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram391_right.bind (run row27686Orientation.signs 9 0x217332102173213032707032a17354717031))).map Grid.toRows)
def box27686_21_gram597_run0 : Option (Grid 12) := box27686_21_gram597_run0Rows.map Grid.ofRows
theorem box27686_21_gram597_run0_eq : (box27686_21_gram391_right.bind (run row27686Orientation.signs 9 0x217332102173213032707032a17354717031)) = box27686_21_gram597_run0 := by decide +kernel

theorem box27686_21_gram597_run : box27686_21_gram391_right.bind (run row27686Orientation.signs 9 0x217332102173213032707032a17354717031) = box27686_21_gram597_run0 :=
  box27686_21_gram597_run0_eq

def box27686_21_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram597_run0 0 0 1 10 (146544375008164) false).map Grid.toRows)
def box27686_21_gram597_left : Option (Grid 12) := box27686_21_gram597_leftRows.map Grid.ofRows
theorem box27686_21_gram597_left_eq : splitChild? row27686Orientation.signs box27686_21_gram597_run0 0 0 1 10 (146544375008164) false = box27686_21_gram597_left := by decide +kernel

def box27686_21_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram597_run0 0 0 1 10 (146544375008164) true).map Grid.toRows)
def box27686_21_gram597_right : Option (Grid 12) := box27686_21_gram597_rightRows.map Grid.ofRows
theorem box27686_21_gram597_right_eq : splitChild? row27686Orientation.signs box27686_21_gram597_run0 0 0 1 10 (146544375008164) true = box27686_21_gram597_right := by decide +kernel

def box27686_21_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram597_left.bind (run row27686Orientation.signs 6 0x217321303210217321303210))).map Grid.toRows)
def box27686_21_gram598_run0 : Option (Grid 12) := box27686_21_gram598_run0Rows.map Grid.ofRows
theorem box27686_21_gram598_run0_eq : (box27686_21_gram597_left.bind (run row27686Orientation.signs 6 0x217321303210217321303210)) = box27686_21_gram598_run0 := by decide +kernel

theorem box27686_21_gram598_run : box27686_21_gram597_left.bind (run row27686Orientation.signs 6 0x217321303210217321303210) = box27686_21_gram598_run0 :=
  box27686_21_gram598_run0_eq

def box27686_21_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram598_run0 0 0 3 7 (-5726427362695) false).map Grid.toRows)
def box27686_21_gram598_left : Option (Grid 12) := box27686_21_gram598_leftRows.map Grid.ofRows
theorem box27686_21_gram598_left_eq : splitChild? row27686Orientation.signs box27686_21_gram598_run0 0 0 3 7 (-5726427362695) false = box27686_21_gram598_left := by decide +kernel

def box27686_21_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram598_run0 0 0 3 7 (-5726427362695) true).map Grid.toRows)
def box27686_21_gram598_right : Option (Grid 12) := box27686_21_gram598_rightRows.map Grid.ofRows
theorem box27686_21_gram598_right_eq : splitChild? row27686Orientation.signs box27686_21_gram598_run0 0 0 3 7 (-5726427362695) true = box27686_21_gram598_right := by decide +kernel

def box27686_21_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram598_right.bind (run row27686Orientation.signs 8 0x21739230213032102173213032102173))).map Grid.toRows)
def box27686_21_gram612_run0 : Option (Grid 12) := box27686_21_gram612_run0Rows.map Grid.ofRows
theorem box27686_21_gram612_run0_eq : (box27686_21_gram598_right.bind (run row27686Orientation.signs 8 0x21739230213032102173213032102173)) = box27686_21_gram612_run0 := by decide +kernel

theorem box27686_21_gram612_run : box27686_21_gram598_right.bind (run row27686Orientation.signs 8 0x21739230213032102173213032102173) = box27686_21_gram612_run0 :=
  box27686_21_gram612_run0_eq

def box27686_21_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram612_run0 0 0 1 7 (-47813236682662) false).map Grid.toRows)
def box27686_21_gram612_left : Option (Grid 12) := box27686_21_gram612_leftRows.map Grid.ofRows
theorem box27686_21_gram612_left_eq : splitChild? row27686Orientation.signs box27686_21_gram612_run0 0 0 1 7 (-47813236682662) false = box27686_21_gram612_left := by decide +kernel

def box27686_21_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram612_run0 0 0 1 7 (-47813236682662) true).map Grid.toRows)
def box27686_21_gram612_right : Option (Grid 12) := box27686_21_gram612_rightRows.map Grid.ofRows
theorem box27686_21_gram612_right_eq : splitChild? row27686Orientation.signs box27686_21_gram612_run0 0 0 1 7 (-47813236682662) true = box27686_21_gram612_right := by decide +kernel

def box27686_21_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram612_left.bind (run row27686Orientation.signs 10 0x6372a931914353714371321043a775a1a471a371))).map Grid.toRows)
def box27686_21_gram613_run0 : Option (Grid 12) := box27686_21_gram613_run0Rows.map Grid.ofRows
theorem box27686_21_gram613_run0_eq : (box27686_21_gram612_left.bind (run row27686Orientation.signs 10 0x6372a931914353714371321043a775a1a471a371)) = box27686_21_gram613_run0 := by decide +kernel

theorem box27686_21_gram613_run : box27686_21_gram612_left.bind (run row27686Orientation.signs 10 0x6372a931914353714371321043a775a1a471a371) = box27686_21_gram613_run0 :=
  box27686_21_gram613_run0_eq

def box27686_21_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram613_run0 0 0 1 10 (131472757580865) false).map Grid.toRows)
def box27686_21_gram613_left : Option (Grid 12) := box27686_21_gram613_leftRows.map Grid.ofRows
theorem box27686_21_gram613_left_eq : splitChild? row27686Orientation.signs box27686_21_gram613_run0 0 0 1 10 (131472757580865) false = box27686_21_gram613_left := by decide +kernel

def box27686_21_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram613_run0 0 0 1 10 (131472757580865) true).map Grid.toRows)
def box27686_21_gram613_right : Option (Grid 12) := box27686_21_gram613_rightRows.map Grid.ofRows
theorem box27686_21_gram613_right_eq : splitChild? row27686Orientation.signs box27686_21_gram613_run0 0 0 1 10 (131472757580865) true = box27686_21_gram613_right := by decide +kernel

theorem box27686_21_gram648_run : box27686_21_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram0_right

def box27686_21_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram0_right 0 0 3 7 (112928075680343) false).map Grid.toRows)
def box27686_21_gram648_left : Option (Grid 12) := box27686_21_gram648_leftRows.map Grid.ofRows
theorem box27686_21_gram648_left_eq : splitChild? row27686Orientation.signs box27686_21_gram0_right 0 0 3 7 (112928075680343) false = box27686_21_gram648_left := by decide +kernel

def box27686_21_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram0_right 0 0 3 7 (112928075680343) true).map Grid.toRows)
def box27686_21_gram648_right : Option (Grid 12) := box27686_21_gram648_rightRows.map Grid.ofRows
theorem box27686_21_gram648_right_eq : splitChild? row27686Orientation.signs box27686_21_gram0_right 0 0 3 7 (112928075680343) true = box27686_21_gram648_right := by decide +kernel

theorem box27686_21_gram649_run : box27686_21_gram648_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram648_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram648_left

def box27686_21_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram648_left 0 0 1 7 (-116401140153567) false).map Grid.toRows)
def box27686_21_gram649_left : Option (Grid 12) := box27686_21_gram649_leftRows.map Grid.ofRows
theorem box27686_21_gram649_left_eq : splitChild? row27686Orientation.signs box27686_21_gram648_left 0 0 1 7 (-116401140153567) false = box27686_21_gram649_left := by decide +kernel

def box27686_21_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram648_left 0 0 1 7 (-116401140153567) true).map Grid.toRows)
def box27686_21_gram649_right : Option (Grid 12) := box27686_21_gram649_rightRows.map Grid.ofRows
theorem box27686_21_gram649_right_eq : splitChild? row27686Orientation.signs box27686_21_gram648_left 0 0 1 7 (-116401140153567) true = box27686_21_gram649_right := by decide +kernel

def box27686_21_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram649_left.bind (run row27686Orientation.signs 9 0x923032102130321021303210917432717531))).map Grid.toRows)
def box27686_21_gram650_run0 : Option (Grid 12) := box27686_21_gram650_run0Rows.map Grid.ofRows
theorem box27686_21_gram650_run0_eq : (box27686_21_gram649_left.bind (run row27686Orientation.signs 9 0x923032102130321021303210917432717531)) = box27686_21_gram650_run0 := by decide +kernel

theorem box27686_21_gram650_run : box27686_21_gram649_left.bind (run row27686Orientation.signs 9 0x923032102130321021303210917432717531) = box27686_21_gram650_run0 :=
  box27686_21_gram650_run0_eq

def box27686_21_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram650_run0 0 0 1 10 (116401140153567) false).map Grid.toRows)
def box27686_21_gram650_left : Option (Grid 12) := box27686_21_gram650_leftRows.map Grid.ofRows
theorem box27686_21_gram650_left_eq : splitChild? row27686Orientation.signs box27686_21_gram650_run0 0 0 1 10 (116401140153567) false = box27686_21_gram650_left := by decide +kernel

def box27686_21_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram650_run0 0 0 1 10 (116401140153567) true).map Grid.toRows)
def box27686_21_gram650_right : Option (Grid 12) := box27686_21_gram650_rightRows.map Grid.ofRows
theorem box27686_21_gram650_right_eq : splitChild? row27686Orientation.signs box27686_21_gram650_run0 0 0 1 10 (116401140153567) true = box27686_21_gram650_right := by decide +kernel

theorem box27686_21_gram713_run : box27686_21_gram649_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram649_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram649_right

def box27686_21_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram649_right 0 0 1 10 (116401140153567) false).map Grid.toRows)
def box27686_21_gram713_left : Option (Grid 12) := box27686_21_gram713_leftRows.map Grid.ofRows
theorem box27686_21_gram713_left_eq : splitChild? row27686Orientation.signs box27686_21_gram649_right 0 0 1 10 (116401140153567) false = box27686_21_gram713_left := by decide +kernel

def box27686_21_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram649_right 0 0 1 10 (116401140153567) true).map Grid.toRows)
def box27686_21_gram713_right : Option (Grid 12) := box27686_21_gram713_rightRows.map Grid.ofRows
theorem box27686_21_gram713_right_eq : splitChild? row27686Orientation.signs box27686_21_gram649_right 0 0 1 10 (116401140153567) true = box27686_21_gram713_right := by decide +kernel

theorem box27686_21_gram714_run : box27686_21_gram713_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram713_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram713_left

def box27686_21_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram713_left 0 0 3 7 (65466274463128) false).map Grid.toRows)
def box27686_21_gram714_left : Option (Grid 12) := box27686_21_gram714_leftRows.map Grid.ofRows
theorem box27686_21_gram714_left_eq : splitChild? row27686Orientation.signs box27686_21_gram713_left 0 0 3 7 (65466274463128) false = box27686_21_gram714_left := by decide +kernel

def box27686_21_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram713_left 0 0 3 7 (65466274463128) true).map Grid.toRows)
def box27686_21_gram714_right : Option (Grid 12) := box27686_21_gram714_rightRows.map Grid.ofRows
theorem box27686_21_gram714_right_eq : splitChild? row27686Orientation.signs box27686_21_gram713_left 0 0 3 7 (65466274463128) true = box27686_21_gram714_right := by decide +kernel

theorem box27686_21_gram715_run : box27686_21_gram714_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram714_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram714_left

def box27686_21_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram714_left 0 0 1 7 (-70675871172964) false).map Grid.toRows)
def box27686_21_gram715_left : Option (Grid 12) := box27686_21_gram715_leftRows.map Grid.ofRows
theorem box27686_21_gram715_left_eq : splitChild? row27686Orientation.signs box27686_21_gram714_left 0 0 1 7 (-70675871172964) false = box27686_21_gram715_left := by decide +kernel

def box27686_21_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram714_left 0 0 1 7 (-70675871172964) true).map Grid.toRows)
def box27686_21_gram715_right : Option (Grid 12) := box27686_21_gram715_rightRows.map Grid.ofRows
theorem box27686_21_gram715_right_eq : splitChild? row27686Orientation.signs box27686_21_gram714_left 0 0 1 7 (-70675871172964) true = box27686_21_gram715_right := by decide +kernel

theorem box27686_21_gram779_run : box27686_21_gram715_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram715_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram715_right

def box27686_21_gram779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram715_right 0 0 1 10 (70675871172963) false).map Grid.toRows)
def box27686_21_gram779_left : Option (Grid 12) := box27686_21_gram779_leftRows.map Grid.ofRows
theorem box27686_21_gram779_left_eq : splitChild? row27686Orientation.signs box27686_21_gram715_right 0 0 1 10 (70675871172963) false = box27686_21_gram779_left := by decide +kernel

def box27686_21_gram779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram715_right 0 0 1 10 (70675871172963) true).map Grid.toRows)
def box27686_21_gram779_right : Option (Grid 12) := box27686_21_gram779_rightRows.map Grid.ofRows
theorem box27686_21_gram779_right_eq : splitChild? row27686Orientation.signs box27686_21_gram715_right 0 0 1 10 (70675871172963) true = box27686_21_gram779_right := by decide +kernel

theorem box27686_21_gram780_run : box27686_21_gram779_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram779_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram779_left

def box27686_21_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram779_left 0 0 3 7 (41735373854520) false).map Grid.toRows)
def box27686_21_gram780_left : Option (Grid 12) := box27686_21_gram780_leftRows.map Grid.ofRows
theorem box27686_21_gram780_left_eq : splitChild? row27686Orientation.signs box27686_21_gram779_left 0 0 3 7 (41735373854520) false = box27686_21_gram780_left := by decide +kernel

def box27686_21_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram779_left 0 0 3 7 (41735373854520) true).map Grid.toRows)
def box27686_21_gram780_right : Option (Grid 12) := box27686_21_gram780_rightRows.map Grid.ofRows
theorem box27686_21_gram780_right_eq : splitChild? row27686Orientation.signs box27686_21_gram779_left 0 0 3 7 (41735373854520) true = box27686_21_gram780_right := by decide +kernel

theorem box27686_21_gram813_run : box27686_21_gram779_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram779_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram779_right

def box27686_21_gram813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram779_right 0 0 3 7 (41735373854520) false).map Grid.toRows)
def box27686_21_gram813_left : Option (Grid 12) := box27686_21_gram813_leftRows.map Grid.ofRows
theorem box27686_21_gram813_left_eq : splitChild? row27686Orientation.signs box27686_21_gram779_right 0 0 3 7 (41735373854520) false = box27686_21_gram813_left := by decide +kernel

def box27686_21_gram813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram779_right 0 0 3 7 (41735373854520) true).map Grid.toRows)
def box27686_21_gram813_right : Option (Grid 12) := box27686_21_gram813_rightRows.map Grid.ofRows
theorem box27686_21_gram813_right_eq : splitChild? row27686Orientation.signs box27686_21_gram779_right 0 0 3 7 (41735373854520) true = box27686_21_gram813_right := by decide +kernel

def box27686_21_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram813_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_21_gram814_run0 : Option (Grid 12) := box27686_21_gram814_run0Rows.map Grid.ofRows
theorem box27686_21_gram814_run0_eq : (box27686_21_gram813_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_21_gram814_run0 := by decide +kernel

theorem box27686_21_gram814_run : box27686_21_gram813_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_21_gram814_run0 :=
  box27686_21_gram814_run0_eq

def box27686_21_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram814_run0 0 0 1 7 (-47813236682662) false).map Grid.toRows)
def box27686_21_gram814_left : Option (Grid 12) := box27686_21_gram814_leftRows.map Grid.ofRows
theorem box27686_21_gram814_left_eq : splitChild? row27686Orientation.signs box27686_21_gram814_run0 0 0 1 7 (-47813236682662) false = box27686_21_gram814_left := by decide +kernel

def box27686_21_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram814_run0 0 0 1 7 (-47813236682662) true).map Grid.toRows)
def box27686_21_gram814_right : Option (Grid 12) := box27686_21_gram814_rightRows.map Grid.ofRows
theorem box27686_21_gram814_right_eq : splitChild? row27686Orientation.signs box27686_21_gram814_run0 0 0 1 7 (-47813236682662) true = box27686_21_gram814_right := by decide +kernel

theorem box27686_21_gram841_run : box27686_21_gram813_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram813_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram813_right

def box27686_21_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram813_right 0 0 1 7 (-47813236682662) false).map Grid.toRows)
def box27686_21_gram841_left : Option (Grid 12) := box27686_21_gram841_leftRows.map Grid.ofRows
theorem box27686_21_gram841_left_eq : splitChild? row27686Orientation.signs box27686_21_gram813_right 0 0 1 7 (-47813236682662) false = box27686_21_gram841_left := by decide +kernel

def box27686_21_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram813_right 0 0 1 7 (-47813236682662) true).map Grid.toRows)
def box27686_21_gram841_right : Option (Grid 12) := box27686_21_gram841_rightRows.map Grid.ofRows
theorem box27686_21_gram841_right_eq : splitChild? row27686Orientation.signs box27686_21_gram813_right 0 0 1 7 (-47813236682662) true = box27686_21_gram841_right := by decide +kernel

def box27686_21_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram841_right.bind (run row27686Orientation.signs 1 0x2130))).map Grid.toRows)
def box27686_21_gram857_run0 : Option (Grid 12) := box27686_21_gram857_run0Rows.map Grid.ofRows
theorem box27686_21_gram857_run0_eq : (box27686_21_gram841_right.bind (run row27686Orientation.signs 1 0x2130)) = box27686_21_gram857_run0 := by decide +kernel

theorem box27686_21_gram857_run : box27686_21_gram841_right.bind (run row27686Orientation.signs 1 0x2130) = box27686_21_gram857_run0 :=
  box27686_21_gram857_run0_eq

def box27686_21_gram857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram857_run0 0 0 1 10 (93538505663265) false).map Grid.toRows)
def box27686_21_gram857_left : Option (Grid 12) := box27686_21_gram857_leftRows.map Grid.ofRows
theorem box27686_21_gram857_left_eq : splitChild? row27686Orientation.signs box27686_21_gram857_run0 0 0 1 10 (93538505663265) false = box27686_21_gram857_left := by decide +kernel

def box27686_21_gram857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram857_run0 0 0 1 10 (93538505663265) true).map Grid.toRows)
def box27686_21_gram857_right : Option (Grid 12) := box27686_21_gram857_rightRows.map Grid.ofRows
theorem box27686_21_gram857_right_eq : splitChild? row27686Orientation.signs box27686_21_gram857_run0 0 0 1 10 (93538505663265) true = box27686_21_gram857_right := by decide +kernel

theorem box27686_21_gram884_run : box27686_21_gram714_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram714_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram714_right

def box27686_21_gram884_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram714_right 0 0 1 7 (-70675871172964) false).map Grid.toRows)
def box27686_21_gram884_left : Option (Grid 12) := box27686_21_gram884_leftRows.map Grid.ofRows
theorem box27686_21_gram884_left_eq : splitChild? row27686Orientation.signs box27686_21_gram714_right 0 0 1 7 (-70675871172964) false = box27686_21_gram884_left := by decide +kernel

def box27686_21_gram884_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram714_right 0 0 1 7 (-70675871172964) true).map Grid.toRows)
def box27686_21_gram884_right : Option (Grid 12) := box27686_21_gram884_rightRows.map Grid.ofRows
theorem box27686_21_gram884_right_eq : splitChild? row27686Orientation.signs box27686_21_gram714_right 0 0 1 7 (-70675871172964) true = box27686_21_gram884_right := by decide +kernel

def box27686_21_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram884_right.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
def box27686_21_gram934_run0 : Option (Grid 12) := box27686_21_gram934_run0Rows.map Grid.ofRows
theorem box27686_21_gram934_run0_eq : (box27686_21_gram884_right.bind (run row27686Orientation.signs 1 0x8471)) = box27686_21_gram934_run0 := by decide +kernel

theorem box27686_21_gram934_run : box27686_21_gram884_right.bind (run row27686Orientation.signs 1 0x8471) = box27686_21_gram934_run0 :=
  box27686_21_gram934_run0_eq

def box27686_21_gram934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram934_run0 0 0 1 10 (70675871172963) false).map Grid.toRows)
def box27686_21_gram934_left : Option (Grid 12) := box27686_21_gram934_leftRows.map Grid.ofRows
theorem box27686_21_gram934_left_eq : splitChild? row27686Orientation.signs box27686_21_gram934_run0 0 0 1 10 (70675871172963) false = box27686_21_gram934_left := by decide +kernel

def box27686_21_gram934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram934_run0 0 0 1 10 (70675871172963) true).map Grid.toRows)
def box27686_21_gram934_right : Option (Grid 12) := box27686_21_gram934_rightRows.map Grid.ofRows
theorem box27686_21_gram934_right_eq : splitChild? row27686Orientation.signs box27686_21_gram934_run0 0 0 1 10 (70675871172963) true = box27686_21_gram934_right := by decide +kernel

theorem box27686_21_gram935_run : box27686_21_gram934_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram934_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram934_left

def box27686_21_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram934_left 0 0 3 7 (89197175071735) false).map Grid.toRows)
def box27686_21_gram935_left : Option (Grid 12) := box27686_21_gram935_leftRows.map Grid.ofRows
theorem box27686_21_gram935_left_eq : splitChild? row27686Orientation.signs box27686_21_gram934_left 0 0 3 7 (89197175071735) false = box27686_21_gram935_left := by decide +kernel

def box27686_21_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram934_left 0 0 3 7 (89197175071735) true).map Grid.toRows)
def box27686_21_gram935_right : Option (Grid 12) := box27686_21_gram935_rightRows.map Grid.ofRows
theorem box27686_21_gram935_right_eq : splitChild? row27686Orientation.signs box27686_21_gram934_left 0 0 3 7 (89197175071735) true = box27686_21_gram935_right := by decide +kernel

theorem box27686_21_gram936_run : box27686_21_gram935_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram935_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram935_left

def box27686_21_gram936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram935_left 0 0 1 7 (-47813236682662) false).map Grid.toRows)
def box27686_21_gram936_left : Option (Grid 12) := box27686_21_gram936_leftRows.map Grid.ofRows
theorem box27686_21_gram936_left_eq : splitChild? row27686Orientation.signs box27686_21_gram935_left 0 0 1 7 (-47813236682662) false = box27686_21_gram936_left := by decide +kernel

def box27686_21_gram936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram935_left 0 0 1 7 (-47813236682662) true).map Grid.toRows)
def box27686_21_gram936_right : Option (Grid 12) := box27686_21_gram936_rightRows.map Grid.ofRows
theorem box27686_21_gram936_right_eq : splitChild? row27686Orientation.signs box27686_21_gram935_left 0 0 1 7 (-47813236682662) true = box27686_21_gram936_right := by decide +kernel

def box27686_21_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram936_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_21_gram938_run0 : Option (Grid 12) := box27686_21_gram938_run0Rows.map Grid.ofRows
theorem box27686_21_gram938_run0_eq : (box27686_21_gram936_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_21_gram938_run0 := by decide +kernel

theorem box27686_21_gram938_run : box27686_21_gram936_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_21_gram938_run0 :=
  box27686_21_gram938_run0_eq

def box27686_21_gram938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram938_run0 0 0 1 10 (47813236682661) false).map Grid.toRows)
def box27686_21_gram938_left : Option (Grid 12) := box27686_21_gram938_leftRows.map Grid.ofRows
theorem box27686_21_gram938_left_eq : splitChild? row27686Orientation.signs box27686_21_gram938_run0 0 0 1 10 (47813236682661) false = box27686_21_gram938_left := by decide +kernel

def box27686_21_gram938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram938_run0 0 0 1 10 (47813236682661) true).map Grid.toRows)
def box27686_21_gram938_right : Option (Grid 12) := box27686_21_gram938_rightRows.map Grid.ofRows
theorem box27686_21_gram938_right_eq : splitChild? row27686Orientation.signs box27686_21_gram938_run0 0 0 1 10 (47813236682661) true = box27686_21_gram938_right := by decide +kernel

theorem box27686_21_gram965_run : box27686_21_gram935_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram935_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram935_right

def box27686_21_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram935_right 0 0 1 7 (-47813236682662) false).map Grid.toRows)
def box27686_21_gram965_left : Option (Grid 12) := box27686_21_gram965_leftRows.map Grid.ofRows
theorem box27686_21_gram965_left_eq : splitChild? row27686Orientation.signs box27686_21_gram935_right 0 0 1 7 (-47813236682662) false = box27686_21_gram965_left := by decide +kernel

def box27686_21_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram935_right 0 0 1 7 (-47813236682662) true).map Grid.toRows)
def box27686_21_gram965_right : Option (Grid 12) := box27686_21_gram965_rightRows.map Grid.ofRows
theorem box27686_21_gram965_right_eq : splitChild? row27686Orientation.signs box27686_21_gram935_right 0 0 1 7 (-47813236682662) true = box27686_21_gram965_right := by decide +kernel

theorem box27686_21_gram967_run : box27686_21_gram965_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram965_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram965_right

def box27686_21_gram967_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram965_right 0 0 1 10 (47813236682661) false).map Grid.toRows)
def box27686_21_gram967_left : Option (Grid 12) := box27686_21_gram967_leftRows.map Grid.ofRows
theorem box27686_21_gram967_left_eq : splitChild? row27686Orientation.signs box27686_21_gram965_right 0 0 1 10 (47813236682661) false = box27686_21_gram967_left := by decide +kernel

def box27686_21_gram967_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram965_right 0 0 1 10 (47813236682661) true).map Grid.toRows)
def box27686_21_gram967_right : Option (Grid 12) := box27686_21_gram967_rightRows.map Grid.ofRows
theorem box27686_21_gram967_right_eq : splitChild? row27686Orientation.signs box27686_21_gram965_right 0 0 1 10 (47813236682661) true = box27686_21_gram967_right := by decide +kernel

theorem box27686_21_gram977_run : box27686_21_gram967_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram967_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram967_right

def box27686_21_gram977_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram967_right 0 0 3 7 (101062625376039) false).map Grid.toRows)
def box27686_21_gram977_left : Option (Grid 12) := box27686_21_gram977_leftRows.map Grid.ofRows
theorem box27686_21_gram977_left_eq : splitChild? row27686Orientation.signs box27686_21_gram967_right 0 0 3 7 (101062625376039) false = box27686_21_gram977_left := by decide +kernel

def box27686_21_gram977_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram967_right 0 0 3 7 (101062625376039) true).map Grid.toRows)
def box27686_21_gram977_right : Option (Grid 12) := box27686_21_gram977_rightRows.map Grid.ofRows
theorem box27686_21_gram977_right_eq : splitChild? row27686Orientation.signs box27686_21_gram967_right 0 0 3 7 (101062625376039) true = box27686_21_gram977_right := by decide +kernel

theorem box27686_21_gram1002_run : box27686_21_gram934_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram934_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram934_right

def box27686_21_gram1002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram934_right 0 0 3 7 (89197175071735) false).map Grid.toRows)
def box27686_21_gram1002_left : Option (Grid 12) := box27686_21_gram1002_leftRows.map Grid.ofRows
theorem box27686_21_gram1002_left_eq : splitChild? row27686Orientation.signs box27686_21_gram934_right 0 0 3 7 (89197175071735) false = box27686_21_gram1002_left := by decide +kernel

def box27686_21_gram1002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram934_right 0 0 3 7 (89197175071735) true).map Grid.toRows)
def box27686_21_gram1002_right : Option (Grid 12) := box27686_21_gram1002_rightRows.map Grid.ofRows
theorem box27686_21_gram1002_right_eq : splitChild? row27686Orientation.signs box27686_21_gram934_right 0 0 3 7 (89197175071735) true = box27686_21_gram1002_right := by decide +kernel

theorem box27686_21_gram1003_run : box27686_21_gram1002_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1002_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1002_left

def box27686_21_gram1003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1002_left 0 0 1 7 (-47813236682662) false).map Grid.toRows)
def box27686_21_gram1003_left : Option (Grid 12) := box27686_21_gram1003_leftRows.map Grid.ofRows
theorem box27686_21_gram1003_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1002_left 0 0 1 7 (-47813236682662) false = box27686_21_gram1003_left := by decide +kernel

def box27686_21_gram1003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1002_left 0 0 1 7 (-47813236682662) true).map Grid.toRows)
def box27686_21_gram1003_right : Option (Grid 12) := box27686_21_gram1003_rightRows.map Grid.ofRows
theorem box27686_21_gram1003_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1002_left 0 0 1 7 (-47813236682662) true = box27686_21_gram1003_right := by decide +kernel

theorem box27686_21_gram1019_run : box27686_21_gram1003_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1003_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1003_right

def box27686_21_gram1019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1003_right 0 0 1 10 (93538505663265) false).map Grid.toRows)
def box27686_21_gram1019_left : Option (Grid 12) := box27686_21_gram1019_leftRows.map Grid.ofRows
theorem box27686_21_gram1019_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1003_right 0 0 1 10 (93538505663265) false = box27686_21_gram1019_left := by decide +kernel

def box27686_21_gram1019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1003_right 0 0 1 10 (93538505663265) true).map Grid.toRows)
def box27686_21_gram1019_right : Option (Grid 12) := box27686_21_gram1019_rightRows.map Grid.ofRows
theorem box27686_21_gram1019_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1003_right 0 0 1 10 (93538505663265) true = box27686_21_gram1019_right := by decide +kernel

theorem box27686_21_gram1020_run : box27686_21_gram1019_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1019_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1019_left

def box27686_21_gram1020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1019_left 0 0 3 7 (77331724767431) false).map Grid.toRows)
def box27686_21_gram1020_left : Option (Grid 12) := box27686_21_gram1020_leftRows.map Grid.ofRows
theorem box27686_21_gram1020_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1019_left 0 0 3 7 (77331724767431) false = box27686_21_gram1020_left := by decide +kernel

def box27686_21_gram1020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1019_left 0 0 3 7 (77331724767431) true).map Grid.toRows)
def box27686_21_gram1020_right : Option (Grid 12) := box27686_21_gram1020_rightRows.map Grid.ofRows
theorem box27686_21_gram1020_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1019_left 0 0 3 7 (77331724767431) true = box27686_21_gram1020_right := by decide +kernel

theorem box27686_21_gram1041_run : box27686_21_gram1019_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1019_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1019_right

def box27686_21_gram1041_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1019_right 0 0 3 7 (77331724767431) false).map Grid.toRows)
def box27686_21_gram1041_left : Option (Grid 12) := box27686_21_gram1041_leftRows.map Grid.ofRows
theorem box27686_21_gram1041_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1019_right 0 0 3 7 (77331724767431) false = box27686_21_gram1041_left := by decide +kernel

def box27686_21_gram1041_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1019_right 0 0 3 7 (77331724767431) true).map Grid.toRows)
def box27686_21_gram1041_right : Option (Grid 12) := box27686_21_gram1041_rightRows.map Grid.ofRows
theorem box27686_21_gram1041_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1019_right 0 0 3 7 (77331724767431) true = box27686_21_gram1041_right := by decide +kernel

theorem box27686_21_gram1072_run : box27686_21_gram1002_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1002_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1002_right

def box27686_21_gram1072_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1002_right 0 0 1 7 (-47813236682662) false).map Grid.toRows)
def box27686_21_gram1072_left : Option (Grid 12) := box27686_21_gram1072_leftRows.map Grid.ofRows
theorem box27686_21_gram1072_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1002_right 0 0 1 7 (-47813236682662) false = box27686_21_gram1072_left := by decide +kernel

def box27686_21_gram1072_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1002_right 0 0 1 7 (-47813236682662) true).map Grid.toRows)
def box27686_21_gram1072_right : Option (Grid 12) := box27686_21_gram1072_rightRows.map Grid.ofRows
theorem box27686_21_gram1072_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1002_right 0 0 1 7 (-47813236682662) true = box27686_21_gram1072_right := by decide +kernel

theorem box27686_21_gram1096_run : box27686_21_gram1072_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1072_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1072_right

def box27686_21_gram1096_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1072_right 0 0 1 10 (93538505663265) false).map Grid.toRows)
def box27686_21_gram1096_left : Option (Grid 12) := box27686_21_gram1096_leftRows.map Grid.ofRows
theorem box27686_21_gram1096_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1072_right 0 0 1 10 (93538505663265) false = box27686_21_gram1096_left := by decide +kernel

def box27686_21_gram1096_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1072_right 0 0 1 10 (93538505663265) true).map Grid.toRows)
def box27686_21_gram1096_right : Option (Grid 12) := box27686_21_gram1096_rightRows.map Grid.ofRows
theorem box27686_21_gram1096_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1072_right 0 0 1 10 (93538505663265) true = box27686_21_gram1096_right := by decide +kernel

theorem box27686_21_gram1097_run : box27686_21_gram1096_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1096_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1096_left

def box27686_21_gram1097_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1096_left 0 0 3 7 (101062625376039) false).map Grid.toRows)
def box27686_21_gram1097_left : Option (Grid 12) := box27686_21_gram1097_leftRows.map Grid.ofRows
theorem box27686_21_gram1097_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1096_left 0 0 3 7 (101062625376039) false = box27686_21_gram1097_left := by decide +kernel

def box27686_21_gram1097_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1096_left 0 0 3 7 (101062625376039) true).map Grid.toRows)
def box27686_21_gram1097_right : Option (Grid 12) := box27686_21_gram1097_rightRows.map Grid.ofRows
theorem box27686_21_gram1097_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1096_left 0 0 3 7 (101062625376039) true = box27686_21_gram1097_right := by decide +kernel

def box27686_21_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1097_right.bind (run row27686Orientation.signs 3 0x927332707031))).map Grid.toRows)
def box27686_21_gram1115_run0 : Option (Grid 12) := box27686_21_gram1115_run0Rows.map Grid.ofRows
theorem box27686_21_gram1115_run0_eq : (box27686_21_gram1097_right.bind (run row27686Orientation.signs 3 0x927332707031)) = box27686_21_gram1115_run0 := by decide +kernel

theorem box27686_21_gram1115_run : box27686_21_gram1097_right.bind (run row27686Orientation.signs 3 0x927332707031) = box27686_21_gram1115_run0 :=
  box27686_21_gram1115_run0_eq

def box27686_21_gram1115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1115_run0 0 0 1 7 (-36381919437511) false).map Grid.toRows)
def box27686_21_gram1115_left : Option (Grid 12) := box27686_21_gram1115_leftRows.map Grid.ofRows
theorem box27686_21_gram1115_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1115_run0 0 0 1 7 (-36381919437511) false = box27686_21_gram1115_left := by decide +kernel

def box27686_21_gram1115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1115_run0 0 0 1 7 (-36381919437511) true).map Grid.toRows)
def box27686_21_gram1115_right : Option (Grid 12) := box27686_21_gram1115_rightRows.map Grid.ofRows
theorem box27686_21_gram1115_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1115_run0 0 0 1 7 (-36381919437511) true = box27686_21_gram1115_right := by decide +kernel

theorem box27686_21_gram1136_run : box27686_21_gram1096_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1096_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1096_right

def box27686_21_gram1136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1096_right 0 0 3 7 (101062625376039) false).map Grid.toRows)
def box27686_21_gram1136_left : Option (Grid 12) := box27686_21_gram1136_leftRows.map Grid.ofRows
theorem box27686_21_gram1136_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1096_right 0 0 3 7 (101062625376039) false = box27686_21_gram1136_left := by decide +kernel

def box27686_21_gram1136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1096_right 0 0 3 7 (101062625376039) true).map Grid.toRows)
def box27686_21_gram1136_right : Option (Grid 12) := box27686_21_gram1136_rightRows.map Grid.ofRows
theorem box27686_21_gram1136_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1096_right 0 0 3 7 (101062625376039) true = box27686_21_gram1136_right := by decide +kernel

def box27686_21_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1136_left.bind (run row27686Orientation.signs 5 0x9230327087a3a3717031))).map Grid.toRows)
def box27686_21_gram1137_run0 : Option (Grid 12) := box27686_21_gram1137_run0Rows.map Grid.ofRows
theorem box27686_21_gram1137_run0_eq : (box27686_21_gram1136_left.bind (run row27686Orientation.signs 5 0x9230327087a3a3717031)) = box27686_21_gram1137_run0 := by decide +kernel

theorem box27686_21_gram1137_run : box27686_21_gram1136_left.bind (run row27686Orientation.signs 5 0x9230327087a3a3717031) = box27686_21_gram1137_run0 :=
  box27686_21_gram1137_run0_eq

def box27686_21_gram1137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1137_run0 0 0 1 7 (-36381919437511) false).map Grid.toRows)
def box27686_21_gram1137_left : Option (Grid 12) := box27686_21_gram1137_leftRows.map Grid.ofRows
theorem box27686_21_gram1137_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1137_run0 0 0 1 7 (-36381919437511) false = box27686_21_gram1137_left := by decide +kernel

def box27686_21_gram1137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1137_run0 0 0 1 7 (-36381919437511) true).map Grid.toRows)
def box27686_21_gram1137_right : Option (Grid 12) := box27686_21_gram1137_rightRows.map Grid.ofRows
theorem box27686_21_gram1137_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1137_run0 0 0 1 7 (-36381919437511) true = box27686_21_gram1137_right := by decide +kernel

def box27686_21_gram1164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1136_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_21_gram1164_run0 : Option (Grid 12) := box27686_21_gram1164_run0Rows.map Grid.ofRows
theorem box27686_21_gram1164_run0_eq : (box27686_21_gram1136_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_21_gram1164_run0 := by decide +kernel

theorem box27686_21_gram1164_run : box27686_21_gram1136_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_21_gram1164_run0 :=
  box27686_21_gram1164_run0_eq

def box27686_21_gram1164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1164_run0 0 0 1 7 (-36381919437511) false).map Grid.toRows)
def box27686_21_gram1164_left : Option (Grid 12) := box27686_21_gram1164_leftRows.map Grid.ofRows
theorem box27686_21_gram1164_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1164_run0 0 0 1 7 (-36381919437511) false = box27686_21_gram1164_left := by decide +kernel

def box27686_21_gram1164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1164_run0 0 0 1 7 (-36381919437511) true).map Grid.toRows)
def box27686_21_gram1164_right : Option (Grid 12) := box27686_21_gram1164_rightRows.map Grid.ofRows
theorem box27686_21_gram1164_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1164_run0 0 0 1 7 (-36381919437511) true = box27686_21_gram1164_right := by decide +kernel

theorem box27686_21_gram1189_run : box27686_21_gram713_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram713_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram713_right

def box27686_21_gram1189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram713_right 0 0 3 7 (65466274463128) false).map Grid.toRows)
def box27686_21_gram1189_left : Option (Grid 12) := box27686_21_gram1189_leftRows.map Grid.ofRows
theorem box27686_21_gram1189_left_eq : splitChild? row27686Orientation.signs box27686_21_gram713_right 0 0 3 7 (65466274463128) false = box27686_21_gram1189_left := by decide +kernel

def box27686_21_gram1189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram713_right 0 0 3 7 (65466274463128) true).map Grid.toRows)
def box27686_21_gram1189_right : Option (Grid 12) := box27686_21_gram1189_rightRows.map Grid.ofRows
theorem box27686_21_gram1189_right_eq : splitChild? row27686Orientation.signs box27686_21_gram713_right 0 0 3 7 (65466274463128) true = box27686_21_gram1189_right := by decide +kernel

theorem box27686_21_gram1190_run : box27686_21_gram1189_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1189_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1189_left

def box27686_21_gram1190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1189_left 0 0 1 7 (-70675871172964) false).map Grid.toRows)
def box27686_21_gram1190_left : Option (Grid 12) := box27686_21_gram1190_leftRows.map Grid.ofRows
theorem box27686_21_gram1190_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1189_left 0 0 1 7 (-70675871172964) false = box27686_21_gram1190_left := by decide +kernel

def box27686_21_gram1190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1189_left 0 0 1 7 (-70675871172964) true).map Grid.toRows)
def box27686_21_gram1190_right : Option (Grid 12) := box27686_21_gram1190_rightRows.map Grid.ofRows
theorem box27686_21_gram1190_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1189_left 0 0 1 7 (-70675871172964) true = box27686_21_gram1190_right := by decide +kernel

theorem box27686_21_gram1191_run : box27686_21_gram1190_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1190_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1190_left

def box27686_21_gram1191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1190_left 0 0 1 10 (162126409134170) false).map Grid.toRows)
def box27686_21_gram1191_left : Option (Grid 12) := box27686_21_gram1191_leftRows.map Grid.ofRows
theorem box27686_21_gram1191_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1190_left 0 0 1 10 (162126409134170) false = box27686_21_gram1191_left := by decide +kernel

def box27686_21_gram1191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1190_left 0 0 1 10 (162126409134170) true).map Grid.toRows)
def box27686_21_gram1191_right : Option (Grid 12) := box27686_21_gram1191_rightRows.map Grid.ofRows
theorem box27686_21_gram1191_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1190_left 0 0 1 10 (162126409134170) true = box27686_21_gram1191_right := by decide +kernel

def box27686_21_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1191_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_21_gram1192_run0 : Option (Grid 12) := box27686_21_gram1192_run0Rows.map Grid.ofRows
theorem box27686_21_gram1192_run0_eq : (box27686_21_gram1191_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_21_gram1192_run0 := by decide +kernel

theorem box27686_21_gram1192_run : box27686_21_gram1191_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_21_gram1192_run0 :=
  box27686_21_gram1192_run0_eq

def box27686_21_gram1192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1192_run0 0 0 3 7 (41735373854520) false).map Grid.toRows)
def box27686_21_gram1192_left : Option (Grid 12) := box27686_21_gram1192_leftRows.map Grid.ofRows
theorem box27686_21_gram1192_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1192_run0 0 0 3 7 (41735373854520) false = box27686_21_gram1192_left := by decide +kernel

def box27686_21_gram1192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1192_run0 0 0 3 7 (41735373854520) true).map Grid.toRows)
def box27686_21_gram1192_right : Option (Grid 12) := box27686_21_gram1192_rightRows.map Grid.ofRows
theorem box27686_21_gram1192_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1192_run0 0 0 3 7 (41735373854520) true = box27686_21_gram1192_right := by decide +kernel

theorem box27686_21_gram1193_run : box27686_21_gram1192_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1192_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1192_left

def box27686_21_gram1193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1192_left 0 0 1 7 (-93538505663266) false).map Grid.toRows)
def box27686_21_gram1193_left : Option (Grid 12) := box27686_21_gram1193_leftRows.map Grid.ofRows
theorem box27686_21_gram1193_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1192_left 0 0 1 7 (-93538505663266) false = box27686_21_gram1193_left := by decide +kernel

def box27686_21_gram1193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1192_left 0 0 1 7 (-93538505663266) true).map Grid.toRows)
def box27686_21_gram1193_right : Option (Grid 12) := box27686_21_gram1193_rightRows.map Grid.ofRows
theorem box27686_21_gram1193_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1192_left 0 0 1 7 (-93538505663266) true = box27686_21_gram1193_right := by decide +kernel

def box27686_21_gram1225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1193_right.bind (run row27686Orientation.signs 8 0x92309541327043a7a4715471a3717031))).map Grid.toRows)
def box27686_21_gram1225_run0 : Option (Grid 12) := box27686_21_gram1225_run0Rows.map Grid.ofRows
theorem box27686_21_gram1225_run0_eq : (box27686_21_gram1193_right.bind (run row27686Orientation.signs 8 0x92309541327043a7a4715471a3717031)) = box27686_21_gram1225_run0 := by decide +kernel

theorem box27686_21_gram1225_run : box27686_21_gram1193_right.bind (run row27686Orientation.signs 8 0x92309541327043a7a4715471a3717031) = box27686_21_gram1225_run0 :=
  box27686_21_gram1225_run0_eq

def box27686_21_gram1225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1225_run0 0 0 1 10 (139263774643868) false).map Grid.toRows)
def box27686_21_gram1225_left : Option (Grid 12) := box27686_21_gram1225_leftRows.map Grid.ofRows
theorem box27686_21_gram1225_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1225_run0 0 0 1 10 (139263774643868) false = box27686_21_gram1225_left := by decide +kernel

def box27686_21_gram1225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1225_run0 0 0 1 10 (139263774643868) true).map Grid.toRows)
def box27686_21_gram1225_right : Option (Grid 12) := box27686_21_gram1225_rightRows.map Grid.ofRows
theorem box27686_21_gram1225_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1225_run0 0 0 1 10 (139263774643868) true = box27686_21_gram1225_right := by decide +kernel

def box27686_21_gram1245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1225_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_21_gram1245_run0 : Option (Grid 12) := box27686_21_gram1245_run0Rows.map Grid.ofRows
theorem box27686_21_gram1245_run0_eq : (box27686_21_gram1225_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_21_gram1245_run0 := by decide +kernel

theorem box27686_21_gram1245_run : box27686_21_gram1225_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_21_gram1245_run0 :=
  box27686_21_gram1245_run0_eq

def box27686_21_gram1245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1245_run0 0 0 3 7 (29869923550216) false).map Grid.toRows)
def box27686_21_gram1245_left : Option (Grid 12) := box27686_21_gram1245_leftRows.map Grid.ofRows
theorem box27686_21_gram1245_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1245_run0 0 0 3 7 (29869923550216) false = box27686_21_gram1245_left := by decide +kernel

def box27686_21_gram1245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1245_run0 0 0 3 7 (29869923550216) true).map Grid.toRows)
def box27686_21_gram1245_right : Option (Grid 12) := box27686_21_gram1245_rightRows.map Grid.ofRows
theorem box27686_21_gram1245_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1245_run0 0 0 3 7 (29869923550216) true = box27686_21_gram1245_right := by decide +kernel

theorem box27686_21_gram1272_run : box27686_21_gram1192_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1192_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1192_right

def box27686_21_gram1272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1192_right 0 0 1 7 (-93538505663266) false).map Grid.toRows)
def box27686_21_gram1272_left : Option (Grid 12) := box27686_21_gram1272_leftRows.map Grid.ofRows
theorem box27686_21_gram1272_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1192_right 0 0 1 7 (-93538505663266) false = box27686_21_gram1272_left := by decide +kernel

def box27686_21_gram1272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1192_right 0 0 1 7 (-93538505663266) true).map Grid.toRows)
def box27686_21_gram1272_right : Option (Grid 12) := box27686_21_gram1272_rightRows.map Grid.ofRows
theorem box27686_21_gram1272_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1192_right 0 0 1 7 (-93538505663266) true = box27686_21_gram1272_right := by decide +kernel

def box27686_21_gram1290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1272_right.bind (run row27686Orientation.signs 6 0x954143a7a4715471a3717031))).map Grid.toRows)
def box27686_21_gram1290_run0 : Option (Grid 12) := box27686_21_gram1290_run0Rows.map Grid.ofRows
theorem box27686_21_gram1290_run0_eq : (box27686_21_gram1272_right.bind (run row27686Orientation.signs 6 0x954143a7a4715471a3717031)) = box27686_21_gram1290_run0 := by decide +kernel

theorem box27686_21_gram1290_run : box27686_21_gram1272_right.bind (run row27686Orientation.signs 6 0x954143a7a4715471a3717031) = box27686_21_gram1290_run0 :=
  box27686_21_gram1290_run0_eq

def box27686_21_gram1290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1290_run0 0 0 1 10 (139263774643868) false).map Grid.toRows)
def box27686_21_gram1290_left : Option (Grid 12) := box27686_21_gram1290_leftRows.map Grid.ofRows
theorem box27686_21_gram1290_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1290_run0 0 0 1 10 (139263774643868) false = box27686_21_gram1290_left := by decide +kernel

def box27686_21_gram1290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1290_run0 0 0 1 10 (139263774643868) true).map Grid.toRows)
def box27686_21_gram1290_right : Option (Grid 12) := box27686_21_gram1290_rightRows.map Grid.ofRows
theorem box27686_21_gram1290_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1290_run0 0 0 1 10 (139263774643868) true = box27686_21_gram1290_right := by decide +kernel

theorem box27686_21_gram1310_run : box27686_21_gram1290_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1290_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1290_right

def box27686_21_gram1310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1290_right 0 0 3 7 (53600824158824) false).map Grid.toRows)
def box27686_21_gram1310_left : Option (Grid 12) := box27686_21_gram1310_leftRows.map Grid.ofRows
theorem box27686_21_gram1310_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1290_right 0 0 3 7 (53600824158824) false = box27686_21_gram1310_left := by decide +kernel

def box27686_21_gram1310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1290_right 0 0 3 7 (53600824158824) true).map Grid.toRows)
def box27686_21_gram1310_right : Option (Grid 12) := box27686_21_gram1310_rightRows.map Grid.ofRows
theorem box27686_21_gram1310_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1290_right 0 0 3 7 (53600824158824) true = box27686_21_gram1310_right := by decide +kernel

def box27686_21_gram1337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1191_right.bind (run row27686Orientation.signs 1 0xa351))).map Grid.toRows)
def box27686_21_gram1337_run0 : Option (Grid 12) := box27686_21_gram1337_run0Rows.map Grid.ofRows
theorem box27686_21_gram1337_run0_eq : (box27686_21_gram1191_right.bind (run row27686Orientation.signs 1 0xa351)) = box27686_21_gram1337_run0 := by decide +kernel

theorem box27686_21_gram1337_run : box27686_21_gram1191_right.bind (run row27686Orientation.signs 1 0xa351) = box27686_21_gram1337_run0 :=
  box27686_21_gram1337_run0_eq

def box27686_21_gram1337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1337_run0 0 0 3 7 (41735373854520) false).map Grid.toRows)
def box27686_21_gram1337_left : Option (Grid 12) := box27686_21_gram1337_leftRows.map Grid.ofRows
theorem box27686_21_gram1337_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1337_run0 0 0 3 7 (41735373854520) false = box27686_21_gram1337_left := by decide +kernel

def box27686_21_gram1337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1337_run0 0 0 3 7 (41735373854520) true).map Grid.toRows)
def box27686_21_gram1337_right : Option (Grid 12) := box27686_21_gram1337_rightRows.map Grid.ofRows
theorem box27686_21_gram1337_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1337_run0 0 0 3 7 (41735373854520) true = box27686_21_gram1337_right := by decide +kernel

theorem box27686_21_gram1378_run : box27686_21_gram1190_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1190_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1190_right

def box27686_21_gram1378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1190_right 0 0 1 10 (161231189341098) false).map Grid.toRows)
def box27686_21_gram1378_left : Option (Grid 12) := box27686_21_gram1378_leftRows.map Grid.ofRows
theorem box27686_21_gram1378_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1190_right 0 0 1 10 (161231189341098) false = box27686_21_gram1378_left := by decide +kernel

def box27686_21_gram1378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1190_right 0 0 1 10 (161231189341098) true).map Grid.toRows)
def box27686_21_gram1378_right : Option (Grid 12) := box27686_21_gram1378_rightRows.map Grid.ofRows
theorem box27686_21_gram1378_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1190_right 0 0 1 10 (161231189341098) true = box27686_21_gram1378_right := by decide +kernel

theorem box27686_21_gram1379_run : box27686_21_gram1378_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1378_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1378_left

def box27686_21_gram1379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1378_left 0 0 3 7 (41735373854520) false).map Grid.toRows)
def box27686_21_gram1379_left : Option (Grid 12) := box27686_21_gram1379_leftRows.map Grid.ofRows
theorem box27686_21_gram1379_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1378_left 0 0 3 7 (41735373854520) false = box27686_21_gram1379_left := by decide +kernel

def box27686_21_gram1379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1378_left 0 0 3 7 (41735373854520) true).map Grid.toRows)
def box27686_21_gram1379_right : Option (Grid 12) := box27686_21_gram1379_rightRows.map Grid.ofRows
theorem box27686_21_gram1379_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1378_left 0 0 3 7 (41735373854520) true = box27686_21_gram1379_right := by decide +kernel

def box27686_21_gram1380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1379_left.bind (run row27686Orientation.signs 3 0x327070327031))).map Grid.toRows)
def box27686_21_gram1380_run0 : Option (Grid 12) := box27686_21_gram1380_run0Rows.map Grid.ofRows
theorem box27686_21_gram1380_run0_eq : (box27686_21_gram1379_left.bind (run row27686Orientation.signs 3 0x327070327031)) = box27686_21_gram1380_run0 := by decide +kernel

theorem box27686_21_gram1380_run : box27686_21_gram1379_left.bind (run row27686Orientation.signs 3 0x327070327031) = box27686_21_gram1380_run0 :=
  box27686_21_gram1380_run0_eq

def box27686_21_gram1380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1380_run0 0 0 1 7 (-47813236682662) false).map Grid.toRows)
def box27686_21_gram1380_left : Option (Grid 12) := box27686_21_gram1380_leftRows.map Grid.ofRows
theorem box27686_21_gram1380_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1380_run0 0 0 1 7 (-47813236682662) false = box27686_21_gram1380_left := by decide +kernel

def box27686_21_gram1380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1380_run0 0 0 1 7 (-47813236682662) true).map Grid.toRows)
def box27686_21_gram1380_right : Option (Grid 12) := box27686_21_gram1380_rightRows.map Grid.ofRows
theorem box27686_21_gram1380_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1380_run0 0 0 1 7 (-47813236682662) true = box27686_21_gram1380_right := by decide +kernel

def box27686_21_gram1381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1380_left.bind (run row27686Orientation.signs 1 0xa371))).map Grid.toRows)
def box27686_21_gram1381_run0 : Option (Grid 12) := box27686_21_gram1381_run0Rows.map Grid.ofRows
theorem box27686_21_gram1381_run0_eq : (box27686_21_gram1380_left.bind (run row27686Orientation.signs 1 0xa371)) = box27686_21_gram1381_run0 := by decide +kernel

theorem box27686_21_gram1381_run : box27686_21_gram1380_left.bind (run row27686Orientation.signs 1 0xa371) = box27686_21_gram1381_run0 :=
  box27686_21_gram1381_run0_eq

def box27686_21_gram1381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1381_run0 0 0 1 10 (138816164747332) false).map Grid.toRows)
def box27686_21_gram1381_left : Option (Grid 12) := box27686_21_gram1381_leftRows.map Grid.ofRows
theorem box27686_21_gram1381_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1381_run0 0 0 1 10 (138816164747332) false = box27686_21_gram1381_left := by decide +kernel

def box27686_21_gram1381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1381_run0 0 0 1 10 (138816164747332) true).map Grid.toRows)
def box27686_21_gram1381_right : Option (Grid 12) := box27686_21_gram1381_rightRows.map Grid.ofRows
theorem box27686_21_gram1381_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1381_run0 0 0 1 10 (138816164747332) true = box27686_21_gram1381_right := by decide +kernel

def box27686_21_gram1382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1381_left.bind (run row27686Orientation.signs 4 0x954143a754a1a471))).map Grid.toRows)
def box27686_21_gram1382_run0 : Option (Grid 12) := box27686_21_gram1382_run0Rows.map Grid.ofRows
theorem box27686_21_gram1382_run0_eq : (box27686_21_gram1381_left.bind (run row27686Orientation.signs 4 0x954143a754a1a471)) = box27686_21_gram1382_run0 := by decide +kernel

theorem box27686_21_gram1382_run : box27686_21_gram1381_left.bind (run row27686Orientation.signs 4 0x954143a754a1a471) = box27686_21_gram1382_run0 :=
  box27686_21_gram1382_run0_eq

def box27686_21_gram1382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1382_run0 0 0 3 7 (29869923550216) false).map Grid.toRows)
def box27686_21_gram1382_left : Option (Grid 12) := box27686_21_gram1382_leftRows.map Grid.ofRows
theorem box27686_21_gram1382_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1382_run0 0 0 3 7 (29869923550216) false = box27686_21_gram1382_left := by decide +kernel

def box27686_21_gram1382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1382_run0 0 0 3 7 (29869923550216) true).map Grid.toRows)
def box27686_21_gram1382_right : Option (Grid 12) := box27686_21_gram1382_rightRows.map Grid.ofRows
theorem box27686_21_gram1382_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1382_run0 0 0 3 7 (29869923550216) true = box27686_21_gram1382_right := by decide +kernel

def box27686_21_gram1405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1381_right.bind (run row27686Orientation.signs 15 0x21303210217332102173321021733210217332102173a471a93192302130))).map Grid.toRows)
def box27686_21_gram1405_run0 : Option (Grid 12) := box27686_21_gram1405_run0Rows.map Grid.ofRows
theorem box27686_21_gram1405_run0_eq : (box27686_21_gram1381_right.bind (run row27686Orientation.signs 15 0x21303210217332102173321021733210217332102173a471a93192302130)) = box27686_21_gram1405_run0 := by decide +kernel

theorem box27686_21_gram1405_run : box27686_21_gram1381_right.bind (run row27686Orientation.signs 15 0x21303210217332102173321021733210217332102173a471a93192302130) = box27686_21_gram1405_run0 :=
  box27686_21_gram1405_run0_eq

def box27686_21_gram1405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1405_run0 0 0 3 7 (29869923550216) false).map Grid.toRows)
def box27686_21_gram1405_left : Option (Grid 12) := box27686_21_gram1405_leftRows.map Grid.ofRows
theorem box27686_21_gram1405_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1405_run0 0 0 3 7 (29869923550216) false = box27686_21_gram1405_left := by decide +kernel

def box27686_21_gram1405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1405_run0 0 0 3 7 (29869923550216) true).map Grid.toRows)
def box27686_21_gram1405_right : Option (Grid 12) := box27686_21_gram1405_rightRows.map Grid.ofRows
theorem box27686_21_gram1405_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1405_run0 0 0 3 7 (29869923550216) true = box27686_21_gram1405_right := by decide +kernel

def box27686_21_gram1428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1380_right.bind (run row27686Orientation.signs 20 0x527321736152213075a3a273527363725371321075a321735371923021303210217375a1a3712130))).map Grid.toRows)
def box27686_21_gram1428_run0 : Option (Grid 12) := box27686_21_gram1428_run0Rows.map Grid.ofRows
theorem box27686_21_gram1428_run0_eq : (box27686_21_gram1380_right.bind (run row27686Orientation.signs 20 0x527321736152213075a3a273527363725371321075a321735371923021303210217375a1a3712130)) = box27686_21_gram1428_run0 := by decide +kernel

theorem box27686_21_gram1428_run : box27686_21_gram1380_right.bind (run row27686Orientation.signs 20 0x527321736152213075a3a273527363725371321075a321735371923021303210217375a1a3712130) = box27686_21_gram1428_run0 :=
  box27686_21_gram1428_run0_eq

def box27686_21_gram1428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1428_run0 0 0 1 10 (138816164747332) false).map Grid.toRows)
def box27686_21_gram1428_left : Option (Grid 12) := box27686_21_gram1428_leftRows.map Grid.ofRows
theorem box27686_21_gram1428_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1428_run0 0 0 1 10 (138816164747332) false = box27686_21_gram1428_left := by decide +kernel

def box27686_21_gram1428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1428_run0 0 0 1 10 (138816164747332) true).map Grid.toRows)
def box27686_21_gram1428_right : Option (Grid 12) := box27686_21_gram1428_rightRows.map Grid.ofRows
theorem box27686_21_gram1428_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1428_run0 0 0 1 10 (138816164747332) true = box27686_21_gram1428_right := by decide +kernel

theorem box27686_21_gram1457_run : box27686_21_gram1379_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1379_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1379_right

def box27686_21_gram1457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1379_right 0 0 1 7 (-47813236682662) false).map Grid.toRows)
def box27686_21_gram1457_left : Option (Grid 12) := box27686_21_gram1457_leftRows.map Grid.ofRows
theorem box27686_21_gram1457_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1379_right 0 0 1 7 (-47813236682662) false = box27686_21_gram1457_left := by decide +kernel

def box27686_21_gram1457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1379_right 0 0 1 7 (-47813236682662) true).map Grid.toRows)
def box27686_21_gram1457_right : Option (Grid 12) := box27686_21_gram1457_rightRows.map Grid.ofRows
theorem box27686_21_gram1457_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1379_right 0 0 1 7 (-47813236682662) true = box27686_21_gram1457_right := by decide +kernel

def box27686_21_gram1458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1457_left.bind (run row27686Orientation.signs 4 0x92303270a3717031))).map Grid.toRows)
def box27686_21_gram1458_run0 : Option (Grid 12) := box27686_21_gram1458_run0Rows.map Grid.ofRows
theorem box27686_21_gram1458_run0_eq : (box27686_21_gram1457_left.bind (run row27686Orientation.signs 4 0x92303270a3717031)) = box27686_21_gram1458_run0 := by decide +kernel

theorem box27686_21_gram1458_run : box27686_21_gram1457_left.bind (run row27686Orientation.signs 4 0x92303270a3717031) = box27686_21_gram1458_run0 :=
  box27686_21_gram1458_run0_eq

def box27686_21_gram1458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1458_run0 0 0 1 10 (138816164747332) false).map Grid.toRows)
def box27686_21_gram1458_left : Option (Grid 12) := box27686_21_gram1458_leftRows.map Grid.ofRows
theorem box27686_21_gram1458_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1458_run0 0 0 1 10 (138816164747332) false = box27686_21_gram1458_left := by decide +kernel

def box27686_21_gram1458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1458_run0 0 0 1 10 (138816164747332) true).map Grid.toRows)
def box27686_21_gram1458_right : Option (Grid 12) := box27686_21_gram1458_rightRows.map Grid.ofRows
theorem box27686_21_gram1458_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1458_run0 0 0 1 10 (138816164747332) true = box27686_21_gram1458_right := by decide +kernel

def box27686_21_gram1459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1458_left.bind (run row27686Orientation.signs 2 0x43a7a471))).map Grid.toRows)
def box27686_21_gram1459_run0 : Option (Grid 12) := box27686_21_gram1459_run0Rows.map Grid.ofRows
theorem box27686_21_gram1459_run0_eq : (box27686_21_gram1458_left.bind (run row27686Orientation.signs 2 0x43a7a471)) = box27686_21_gram1459_run0 := by decide +kernel

theorem box27686_21_gram1459_run : box27686_21_gram1458_left.bind (run row27686Orientation.signs 2 0x43a7a471) = box27686_21_gram1459_run0 :=
  box27686_21_gram1459_run0_eq

def box27686_21_gram1459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1459_run0 0 0 3 7 (53600824158824) false).map Grid.toRows)
def box27686_21_gram1459_left : Option (Grid 12) := box27686_21_gram1459_leftRows.map Grid.ofRows
theorem box27686_21_gram1459_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1459_run0 0 0 3 7 (53600824158824) false = box27686_21_gram1459_left := by decide +kernel

def box27686_21_gram1459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1459_run0 0 0 3 7 (53600824158824) true).map Grid.toRows)
def box27686_21_gram1459_right : Option (Grid 12) := box27686_21_gram1459_rightRows.map Grid.ofRows
theorem box27686_21_gram1459_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1459_run0 0 0 3 7 (53600824158824) true = box27686_21_gram1459_right := by decide +kernel

def box27686_21_gram1486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1458_right.bind (run row27686Orientation.signs 2 0xa471a931))).map Grid.toRows)
def box27686_21_gram1486_run0 : Option (Grid 12) := box27686_21_gram1486_run0Rows.map Grid.ofRows
theorem box27686_21_gram1486_run0_eq : (box27686_21_gram1458_right.bind (run row27686Orientation.signs 2 0xa471a931)) = box27686_21_gram1486_run0 := by decide +kernel

theorem box27686_21_gram1486_run : box27686_21_gram1458_right.bind (run row27686Orientation.signs 2 0xa471a931) = box27686_21_gram1486_run0 :=
  box27686_21_gram1486_run0_eq

def box27686_21_gram1486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1486_run0 0 0 3 7 (53600824158824) false).map Grid.toRows)
def box27686_21_gram1486_left : Option (Grid 12) := box27686_21_gram1486_leftRows.map Grid.ofRows
theorem box27686_21_gram1486_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1486_run0 0 0 3 7 (53600824158824) false = box27686_21_gram1486_left := by decide +kernel

def box27686_21_gram1486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1486_run0 0 0 3 7 (53600824158824) true).map Grid.toRows)
def box27686_21_gram1486_right : Option (Grid 12) := box27686_21_gram1486_rightRows.map Grid.ofRows
theorem box27686_21_gram1486_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1486_run0 0 0 3 7 (53600824158824) true = box27686_21_gram1486_right := by decide +kernel

def box27686_21_gram1513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1457_right.bind (run row27686Orientation.signs 7 0x9230213032102130321021303210))).map Grid.toRows)
def box27686_21_gram1513_run0 : Option (Grid 12) := box27686_21_gram1513_run0Rows.map Grid.ofRows
theorem box27686_21_gram1513_run0_eq : (box27686_21_gram1457_right.bind (run row27686Orientation.signs 7 0x9230213032102130321021303210)) = box27686_21_gram1513_run0 := by decide +kernel

theorem box27686_21_gram1513_run : box27686_21_gram1457_right.bind (run row27686Orientation.signs 7 0x9230213032102130321021303210) = box27686_21_gram1513_run0 :=
  box27686_21_gram1513_run0_eq

def box27686_21_gram1513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1513_run0 0 0 1 10 (138816164747332) false).map Grid.toRows)
def box27686_21_gram1513_left : Option (Grid 12) := box27686_21_gram1513_leftRows.map Grid.ofRows
theorem box27686_21_gram1513_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1513_run0 0 0 1 10 (138816164747332) false = box27686_21_gram1513_left := by decide +kernel

def box27686_21_gram1513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1513_run0 0 0 1 10 (138816164747332) true).map Grid.toRows)
def box27686_21_gram1513_right : Option (Grid 12) := box27686_21_gram1513_rightRows.map Grid.ofRows
theorem box27686_21_gram1513_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1513_run0 0 0 1 10 (138816164747332) true = box27686_21_gram1513_right := by decide +kernel

def box27686_21_gram1514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1513_left.bind (run row27686Orientation.signs 12 0x63722130321021732130321021733210217375a1a4713210))).map Grid.toRows)
def box27686_21_gram1514_run0 : Option (Grid 12) := box27686_21_gram1514_run0Rows.map Grid.ofRows
theorem box27686_21_gram1514_run0_eq : (box27686_21_gram1513_left.bind (run row27686Orientation.signs 12 0x63722130321021732130321021733210217375a1a4713210)) = box27686_21_gram1514_run0 := by decide +kernel

theorem box27686_21_gram1514_run : box27686_21_gram1513_left.bind (run row27686Orientation.signs 12 0x63722130321021732130321021733210217375a1a4713210) = box27686_21_gram1514_run0 :=
  box27686_21_gram1514_run0_eq

def box27686_21_gram1514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1514_run0 0 0 3 7 (53600824158824) false).map Grid.toRows)
def box27686_21_gram1514_left : Option (Grid 12) := box27686_21_gram1514_leftRows.map Grid.ofRows
theorem box27686_21_gram1514_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1514_run0 0 0 3 7 (53600824158824) false = box27686_21_gram1514_left := by decide +kernel

def box27686_21_gram1514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1514_run0 0 0 3 7 (53600824158824) true).map Grid.toRows)
def box27686_21_gram1514_right : Option (Grid 12) := box27686_21_gram1514_rightRows.map Grid.ofRows
theorem box27686_21_gram1514_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1514_run0 0 0 3 7 (53600824158824) true = box27686_21_gram1514_right := by decide +kernel

def box27686_21_gram1547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1513_right.bind (run row27686Orientation.signs 19 0x637276a23210a27321732130321021732130321021733210217375a154a1a471a37121303210))).map Grid.toRows)
def box27686_21_gram1547_run0 : Option (Grid 12) := box27686_21_gram1547_run0Rows.map Grid.ofRows
theorem box27686_21_gram1547_run0_eq : (box27686_21_gram1513_right.bind (run row27686Orientation.signs 19 0x637276a23210a27321732130321021732130321021733210217375a154a1a471a37121303210)) = box27686_21_gram1547_run0 := by decide +kernel

theorem box27686_21_gram1547_run : box27686_21_gram1513_right.bind (run row27686Orientation.signs 19 0x637276a23210a27321732130321021732130321021733210217375a154a1a471a37121303210) = box27686_21_gram1547_run0 :=
  box27686_21_gram1547_run0_eq

def box27686_21_gram1547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1547_run0 0 0 3 7 (53600824158824) false).map Grid.toRows)
def box27686_21_gram1547_left : Option (Grid 12) := box27686_21_gram1547_leftRows.map Grid.ofRows
theorem box27686_21_gram1547_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1547_run0 0 0 3 7 (53600824158824) false = box27686_21_gram1547_left := by decide +kernel

def box27686_21_gram1547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1547_run0 0 0 3 7 (53600824158824) true).map Grid.toRows)
def box27686_21_gram1547_right : Option (Grid 12) := box27686_21_gram1547_rightRows.map Grid.ofRows
theorem box27686_21_gram1547_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1547_run0 0 0 3 7 (53600824158824) true = box27686_21_gram1547_right := by decide +kernel

theorem box27686_21_gram1579_run : box27686_21_gram1189_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1189_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1189_right

def box27686_21_gram1579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1189_right 0 0 1 7 (-70675871172964) false).map Grid.toRows)
def box27686_21_gram1579_left : Option (Grid 12) := box27686_21_gram1579_leftRows.map Grid.ofRows
theorem box27686_21_gram1579_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1189_right 0 0 1 7 (-70675871172964) false = box27686_21_gram1579_left := by decide +kernel

def box27686_21_gram1579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1189_right 0 0 1 7 (-70675871172964) true).map Grid.toRows)
def box27686_21_gram1579_right : Option (Grid 12) := box27686_21_gram1579_rightRows.map Grid.ofRows
theorem box27686_21_gram1579_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1189_right 0 0 1 7 (-70675871172964) true = box27686_21_gram1579_right := by decide +kernel

theorem box27686_21_gram1580_run : box27686_21_gram1579_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1579_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1579_left

def box27686_21_gram1580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1579_left 0 0 1 10 (162126409134170) false).map Grid.toRows)
def box27686_21_gram1580_left : Option (Grid 12) := box27686_21_gram1580_leftRows.map Grid.ofRows
theorem box27686_21_gram1580_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1579_left 0 0 1 10 (162126409134170) false = box27686_21_gram1580_left := by decide +kernel

def box27686_21_gram1580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1579_left 0 0 1 10 (162126409134170) true).map Grid.toRows)
def box27686_21_gram1580_right : Option (Grid 12) := box27686_21_gram1580_rightRows.map Grid.ofRows
theorem box27686_21_gram1580_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1579_left 0 0 1 10 (162126409134170) true = box27686_21_gram1580_right := by decide +kernel

def box27686_21_gram1581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1580_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_21_gram1581_run0 : Option (Grid 12) := box27686_21_gram1581_run0Rows.map Grid.ofRows
theorem box27686_21_gram1581_run0_eq : (box27686_21_gram1580_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_21_gram1581_run0 := by decide +kernel

theorem box27686_21_gram1581_run : box27686_21_gram1580_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_21_gram1581_run0 :=
  box27686_21_gram1581_run0_eq

def box27686_21_gram1581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1581_run0 0 0 3 7 (89197175071735) false).map Grid.toRows)
def box27686_21_gram1581_left : Option (Grid 12) := box27686_21_gram1581_leftRows.map Grid.ofRows
theorem box27686_21_gram1581_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1581_run0 0 0 3 7 (89197175071735) false = box27686_21_gram1581_left := by decide +kernel

def box27686_21_gram1581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1581_run0 0 0 3 7 (89197175071735) true).map Grid.toRows)
def box27686_21_gram1581_right : Option (Grid 12) := box27686_21_gram1581_rightRows.map Grid.ofRows
theorem box27686_21_gram1581_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1581_run0 0 0 3 7 (89197175071735) true = box27686_21_gram1581_right := by decide +kernel

theorem box27686_21_gram1582_run : box27686_21_gram1581_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1581_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1581_left

def box27686_21_gram1582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1581_left 0 0 1 7 (-93538505663266) false).map Grid.toRows)
def box27686_21_gram1582_left : Option (Grid 12) := box27686_21_gram1582_leftRows.map Grid.ofRows
theorem box27686_21_gram1582_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1581_left 0 0 1 7 (-93538505663266) false = box27686_21_gram1582_left := by decide +kernel

def box27686_21_gram1582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1581_left 0 0 1 7 (-93538505663266) true).map Grid.toRows)
def box27686_21_gram1582_right : Option (Grid 12) := box27686_21_gram1582_rightRows.map Grid.ofRows
theorem box27686_21_gram1582_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1581_left 0 0 1 7 (-93538505663266) true = box27686_21_gram1582_right := by decide +kernel

def box27686_21_gram1588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1582_right.bind (run row27686Orientation.signs 5 0x95415431437197317031))).map Grid.toRows)
def box27686_21_gram1588_run0 : Option (Grid 12) := box27686_21_gram1588_run0Rows.map Grid.ofRows
theorem box27686_21_gram1588_run0_eq : (box27686_21_gram1582_right.bind (run row27686Orientation.signs 5 0x95415431437197317031)) = box27686_21_gram1588_run0 := by decide +kernel

theorem box27686_21_gram1588_run : box27686_21_gram1582_right.bind (run row27686Orientation.signs 5 0x95415431437197317031) = box27686_21_gram1588_run0 :=
  box27686_21_gram1588_run0_eq

def box27686_21_gram1588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1588_run0 0 0 1 10 (139263774643868) false).map Grid.toRows)
def box27686_21_gram1588_left : Option (Grid 12) := box27686_21_gram1588_leftRows.map Grid.ofRows
theorem box27686_21_gram1588_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1588_run0 0 0 1 10 (139263774643868) false = box27686_21_gram1588_left := by decide +kernel

def box27686_21_gram1588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1588_run0 0 0 1 10 (139263774643868) true).map Grid.toRows)
def box27686_21_gram1588_right : Option (Grid 12) := box27686_21_gram1588_rightRows.map Grid.ofRows
theorem box27686_21_gram1588_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1588_run0 0 0 1 10 (139263774643868) true = box27686_21_gram1588_right := by decide +kernel

theorem box27686_21_gram1643_run : box27686_21_gram1579_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1579_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1579_right

def box27686_21_gram1643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1579_right 0 0 1 10 (162126409134170) false).map Grid.toRows)
def box27686_21_gram1643_left : Option (Grid 12) := box27686_21_gram1643_leftRows.map Grid.ofRows
theorem box27686_21_gram1643_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1579_right 0 0 1 10 (162126409134170) false = box27686_21_gram1643_left := by decide +kernel

def box27686_21_gram1643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1579_right 0 0 1 10 (162126409134170) true).map Grid.toRows)
def box27686_21_gram1643_right : Option (Grid 12) := box27686_21_gram1643_rightRows.map Grid.ofRows
theorem box27686_21_gram1643_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1579_right 0 0 1 10 (162126409134170) true = box27686_21_gram1643_right := by decide +kernel

theorem box27686_21_gram1644_run : box27686_21_gram1643_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1643_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1643_left

def box27686_21_gram1644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1643_left 0 0 3 7 (89197175071735) false).map Grid.toRows)
def box27686_21_gram1644_left : Option (Grid 12) := box27686_21_gram1644_leftRows.map Grid.ofRows
theorem box27686_21_gram1644_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1643_left 0 0 3 7 (89197175071735) false = box27686_21_gram1644_left := by decide +kernel

def box27686_21_gram1644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1643_left 0 0 3 7 (89197175071735) true).map Grid.toRows)
def box27686_21_gram1644_right : Option (Grid 12) := box27686_21_gram1644_rightRows.map Grid.ofRows
theorem box27686_21_gram1644_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1643_left 0 0 3 7 (89197175071735) true = box27686_21_gram1644_right := by decide +kernel

theorem box27686_21_gram1645_run : box27686_21_gram1644_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1644_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1644_left

def box27686_21_gram1645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1644_left 0 0 1 7 (-47813236682662) false).map Grid.toRows)
def box27686_21_gram1645_left : Option (Grid 12) := box27686_21_gram1645_leftRows.map Grid.ofRows
theorem box27686_21_gram1645_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1644_left 0 0 1 7 (-47813236682662) false = box27686_21_gram1645_left := by decide +kernel

def box27686_21_gram1645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1644_left 0 0 1 7 (-47813236682662) true).map Grid.toRows)
def box27686_21_gram1645_right : Option (Grid 12) := box27686_21_gram1645_rightRows.map Grid.ofRows
theorem box27686_21_gram1645_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1644_left 0 0 1 7 (-47813236682662) true = box27686_21_gram1645_right := by decide +kernel

def box27686_21_gram1646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1645_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_21_gram1646_run0 : Option (Grid 12) := box27686_21_gram1646_run0Rows.map Grid.ofRows
theorem box27686_21_gram1646_run0_eq : (box27686_21_gram1645_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_21_gram1646_run0 := by decide +kernel

theorem box27686_21_gram1646_run : box27686_21_gram1645_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_21_gram1646_run0 :=
  box27686_21_gram1646_run0_eq

def box27686_21_gram1646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1646_run0 0 0 1 10 (139263774643868) false).map Grid.toRows)
def box27686_21_gram1646_left : Option (Grid 12) := box27686_21_gram1646_leftRows.map Grid.ofRows
theorem box27686_21_gram1646_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1646_run0 0 0 1 10 (139263774643868) false = box27686_21_gram1646_left := by decide +kernel

def box27686_21_gram1646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1646_run0 0 0 1 10 (139263774643868) true).map Grid.toRows)
def box27686_21_gram1646_right : Option (Grid 12) := box27686_21_gram1646_rightRows.map Grid.ofRows
theorem box27686_21_gram1646_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1646_run0 0 0 1 10 (139263774643868) true = box27686_21_gram1646_right := by decide +kernel

def box27686_21_gram1647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1646_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_21_gram1647_run0 : Option (Grid 12) := box27686_21_gram1647_run0Rows.map Grid.ofRows
theorem box27686_21_gram1647_run0_eq : (box27686_21_gram1646_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_21_gram1647_run0 := by decide +kernel

theorem box27686_21_gram1647_run : box27686_21_gram1646_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_21_gram1647_run0 :=
  box27686_21_gram1647_run0_eq

def box27686_21_gram1647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1647_run0 0 0 3 7 (77331724767431) false).map Grid.toRows)
def box27686_21_gram1647_left : Option (Grid 12) := box27686_21_gram1647_leftRows.map Grid.ofRows
theorem box27686_21_gram1647_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1647_run0 0 0 3 7 (77331724767431) false = box27686_21_gram1647_left := by decide +kernel

def box27686_21_gram1647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1647_run0 0 0 3 7 (77331724767431) true).map Grid.toRows)
def box27686_21_gram1647_right : Option (Grid 12) := box27686_21_gram1647_rightRows.map Grid.ofRows
theorem box27686_21_gram1647_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1647_run0 0 0 3 7 (77331724767431) true = box27686_21_gram1647_right := by decide +kernel

def box27686_21_gram1701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1645_right.bind (run row27686Orientation.signs 3 0x3270a0727031))).map Grid.toRows)
def box27686_21_gram1701_run0 : Option (Grid 12) := box27686_21_gram1701_run0Rows.map Grid.ofRows
theorem box27686_21_gram1701_run0_eq : (box27686_21_gram1645_right.bind (run row27686Orientation.signs 3 0x3270a0727031)) = box27686_21_gram1701_run0 := by decide +kernel

theorem box27686_21_gram1701_run : box27686_21_gram1645_right.bind (run row27686Orientation.signs 3 0x3270a0727031) = box27686_21_gram1701_run0 :=
  box27686_21_gram1701_run0_eq

def box27686_21_gram1701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1701_run0 0 0 1 10 (139263774643868) false).map Grid.toRows)
def box27686_21_gram1701_left : Option (Grid 12) := box27686_21_gram1701_leftRows.map Grid.ofRows
theorem box27686_21_gram1701_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1701_run0 0 0 1 10 (139263774643868) false = box27686_21_gram1701_left := by decide +kernel

def box27686_21_gram1701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1701_run0 0 0 1 10 (139263774643868) true).map Grid.toRows)
def box27686_21_gram1701_right : Option (Grid 12) := box27686_21_gram1701_rightRows.map Grid.ofRows
theorem box27686_21_gram1701_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1701_run0 0 0 1 10 (139263774643868) true = box27686_21_gram1701_right := by decide +kernel

def box27686_21_gram1702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1701_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_21_gram1702_run0 : Option (Grid 12) := box27686_21_gram1702_run0Rows.map Grid.ofRows
theorem box27686_21_gram1702_run0_eq : (box27686_21_gram1701_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_21_gram1702_run0 := by decide +kernel

theorem box27686_21_gram1702_run : box27686_21_gram1701_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_21_gram1702_run0 :=
  box27686_21_gram1702_run0_eq

def box27686_21_gram1702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1702_run0 0 0 3 7 (77331724767431) false).map Grid.toRows)
def box27686_21_gram1702_left : Option (Grid 12) := box27686_21_gram1702_leftRows.map Grid.ofRows
theorem box27686_21_gram1702_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1702_run0 0 0 3 7 (77331724767431) false = box27686_21_gram1702_left := by decide +kernel

def box27686_21_gram1702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1702_run0 0 0 3 7 (77331724767431) true).map Grid.toRows)
def box27686_21_gram1702_right : Option (Grid 12) := box27686_21_gram1702_rightRows.map Grid.ofRows
theorem box27686_21_gram1702_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1702_run0 0 0 3 7 (77331724767431) true = box27686_21_gram1702_right := by decide +kernel

theorem box27686_21_gram1734_run : box27686_21_gram1644_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1644_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1644_right

def box27686_21_gram1734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1644_right 0 0 1 7 (-47813236682662) false).map Grid.toRows)
def box27686_21_gram1734_left : Option (Grid 12) := box27686_21_gram1734_leftRows.map Grid.ofRows
theorem box27686_21_gram1734_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1644_right 0 0 1 7 (-47813236682662) false = box27686_21_gram1734_left := by decide +kernel

def box27686_21_gram1734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1644_right 0 0 1 7 (-47813236682662) true).map Grid.toRows)
def box27686_21_gram1734_right : Option (Grid 12) := box27686_21_gram1734_rightRows.map Grid.ofRows
theorem box27686_21_gram1734_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1644_right 0 0 1 7 (-47813236682662) true = box27686_21_gram1734_right := by decide +kernel

def box27686_21_gram1735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1734_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_21_gram1735_run0 : Option (Grid 12) := box27686_21_gram1735_run0Rows.map Grid.ofRows
theorem box27686_21_gram1735_run0_eq : (box27686_21_gram1734_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_21_gram1735_run0 := by decide +kernel

theorem box27686_21_gram1735_run : box27686_21_gram1734_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_21_gram1735_run0 :=
  box27686_21_gram1735_run0_eq

def box27686_21_gram1735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1735_run0 0 0 1 10 (139263774643868) false).map Grid.toRows)
def box27686_21_gram1735_left : Option (Grid 12) := box27686_21_gram1735_leftRows.map Grid.ofRows
theorem box27686_21_gram1735_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1735_run0 0 0 1 10 (139263774643868) false = box27686_21_gram1735_left := by decide +kernel

def box27686_21_gram1735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1735_run0 0 0 1 10 (139263774643868) true).map Grid.toRows)
def box27686_21_gram1735_right : Option (Grid 12) := box27686_21_gram1735_rightRows.map Grid.ofRows
theorem box27686_21_gram1735_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1735_run0 0 0 1 10 (139263774643868) true = box27686_21_gram1735_right := by decide +kernel

def box27686_21_gram1736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1735_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
def box27686_21_gram1736_run0 : Option (Grid 12) := box27686_21_gram1736_run0Rows.map Grid.ofRows
theorem box27686_21_gram1736_run0_eq : (box27686_21_gram1735_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_21_gram1736_run0 := by decide +kernel

theorem box27686_21_gram1736_run : box27686_21_gram1735_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_21_gram1736_run0 :=
  box27686_21_gram1736_run0_eq

def box27686_21_gram1736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1736_run0 0 0 3 7 (101062625376039) false).map Grid.toRows)
def box27686_21_gram1736_left : Option (Grid 12) := box27686_21_gram1736_leftRows.map Grid.ofRows
theorem box27686_21_gram1736_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1736_run0 0 0 3 7 (101062625376039) false = box27686_21_gram1736_left := by decide +kernel

def box27686_21_gram1736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1736_run0 0 0 3 7 (101062625376039) true).map Grid.toRows)
def box27686_21_gram1736_right : Option (Grid 12) := box27686_21_gram1736_rightRows.map Grid.ofRows
theorem box27686_21_gram1736_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1736_run0 0 0 3 7 (101062625376039) true = box27686_21_gram1736_right := by decide +kernel

def box27686_21_gram1806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram648_right.bind (run row27686Orientation.signs 2 0x32102130))).map Grid.toRows)
def box27686_21_gram1806_run0 : Option (Grid 12) := box27686_21_gram1806_run0Rows.map Grid.ofRows
theorem box27686_21_gram1806_run0_eq : (box27686_21_gram648_right.bind (run row27686Orientation.signs 2 0x32102130)) = box27686_21_gram1806_run0 := by decide +kernel

theorem box27686_21_gram1806_run : box27686_21_gram648_right.bind (run row27686Orientation.signs 2 0x32102130) = box27686_21_gram1806_run0 :=
  box27686_21_gram1806_run0_eq

def box27686_21_gram1806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1806_run0 0 0 1 10 (116401140153567) false).map Grid.toRows)
def box27686_21_gram1806_left : Option (Grid 12) := box27686_21_gram1806_leftRows.map Grid.ofRows
theorem box27686_21_gram1806_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1806_run0 0 0 1 10 (116401140153567) false = box27686_21_gram1806_left := by decide +kernel

def box27686_21_gram1806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1806_run0 0 0 1 10 (116401140153567) true).map Grid.toRows)
def box27686_21_gram1806_right : Option (Grid 12) := box27686_21_gram1806_rightRows.map Grid.ofRows
theorem box27686_21_gram1806_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1806_run0 0 0 1 10 (116401140153567) true = box27686_21_gram1806_right := by decide +kernel

theorem box27686_21_gram1807_run : box27686_21_gram1806_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1806_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1806_left

def box27686_21_gram1807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1806_left 0 0 1 7 (-82890168948621) false).map Grid.toRows)
def box27686_21_gram1807_left : Option (Grid 12) := box27686_21_gram1807_leftRows.map Grid.ofRows
theorem box27686_21_gram1807_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1806_left 0 0 1 7 (-82890168948621) false = box27686_21_gram1807_left := by decide +kernel

def box27686_21_gram1807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1806_left 0 0 1 7 (-82890168948621) true).map Grid.toRows)
def box27686_21_gram1807_right : Option (Grid 12) := box27686_21_gram1807_rightRows.map Grid.ofRows
theorem box27686_21_gram1807_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1806_left 0 0 1 7 (-82890168948621) true = box27686_21_gram1807_right := by decide +kernel

theorem box27686_21_gram1809_run : box27686_21_gram1807_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1807_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1807_right

def box27686_21_gram1809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1807_right 0 0 3 7 (160389876897558) false).map Grid.toRows)
def box27686_21_gram1809_left : Option (Grid 12) := box27686_21_gram1809_leftRows.map Grid.ofRows
theorem box27686_21_gram1809_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1807_right 0 0 3 7 (160389876897558) false = box27686_21_gram1809_left := by decide +kernel

def box27686_21_gram1809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1807_right 0 0 3 7 (160389876897558) true).map Grid.toRows)
def box27686_21_gram1809_right : Option (Grid 12) := box27686_21_gram1809_rightRows.map Grid.ofRows
theorem box27686_21_gram1809_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1807_right 0 0 3 7 (160389876897558) true = box27686_21_gram1809_right := by decide +kernel

theorem box27686_21_gram1810_run : box27686_21_gram1809_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1809_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1809_left

def box27686_21_gram1810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1809_left 0 0 1 10 (70675871172963) false).map Grid.toRows)
def box27686_21_gram1810_left : Option (Grid 12) := box27686_21_gram1810_leftRows.map Grid.ofRows
theorem box27686_21_gram1810_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1809_left 0 0 1 10 (70675871172963) false = box27686_21_gram1810_left := by decide +kernel

def box27686_21_gram1810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1809_left 0 0 1 10 (70675871172963) true).map Grid.toRows)
def box27686_21_gram1810_right : Option (Grid 12) := box27686_21_gram1810_rightRows.map Grid.ofRows
theorem box27686_21_gram1810_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1809_left 0 0 1 10 (70675871172963) true = box27686_21_gram1810_right := by decide +kernel

def box27686_21_gram1822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1810_right.bind (run row27686Orientation.signs 1 0xa381))).map Grid.toRows)
def box27686_21_gram1822_run0 : Option (Grid 12) := box27686_21_gram1822_run0Rows.map Grid.ofRows
theorem box27686_21_gram1822_run0_eq : (box27686_21_gram1810_right.bind (run row27686Orientation.signs 1 0xa381)) = box27686_21_gram1822_run0 := by decide +kernel

theorem box27686_21_gram1822_run : box27686_21_gram1810_right.bind (run row27686Orientation.signs 1 0xa381) = box27686_21_gram1822_run0 :=
  box27686_21_gram1822_run0_eq

def box27686_21_gram1822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1822_run0 0 0 1 7 (-53920385570491) false).map Grid.toRows)
def box27686_21_gram1822_left : Option (Grid 12) := box27686_21_gram1822_leftRows.map Grid.ofRows
theorem box27686_21_gram1822_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1822_run0 0 0 1 7 (-53920385570491) false = box27686_21_gram1822_left := by decide +kernel

def box27686_21_gram1822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1822_run0 0 0 1 7 (-53920385570491) true).map Grid.toRows)
def box27686_21_gram1822_right : Option (Grid 12) := box27686_21_gram1822_rightRows.map Grid.ofRows
theorem box27686_21_gram1822_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1822_run0 0 0 1 7 (-53920385570491) true = box27686_21_gram1822_right := by decide +kernel

theorem box27686_21_gram1828_run : box27686_21_gram1822_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1822_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1822_right

def box27686_21_gram1828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1822_right 0 0 3 7 (136658976288950) false).map Grid.toRows)
def box27686_21_gram1828_left : Option (Grid 12) := box27686_21_gram1828_leftRows.map Grid.ofRows
theorem box27686_21_gram1828_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1822_right 0 0 3 7 (136658976288950) false = box27686_21_gram1828_left := by decide +kernel

def box27686_21_gram1828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1822_right 0 0 3 7 (136658976288950) true).map Grid.toRows)
def box27686_21_gram1828_right : Option (Grid 12) := box27686_21_gram1828_rightRows.map Grid.ofRows
theorem box27686_21_gram1828_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1822_right 0 0 3 7 (136658976288950) true = box27686_21_gram1828_right := by decide +kernel

def box27686_21_gram1829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1828_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_21_gram1829_run0 : Option (Grid 12) := box27686_21_gram1829_run0Rows.map Grid.ofRows
theorem box27686_21_gram1829_run0_eq : (box27686_21_gram1828_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_21_gram1829_run0 := by decide +kernel

theorem box27686_21_gram1829_run : box27686_21_gram1828_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_21_gram1829_run0 :=
  box27686_21_gram1829_run0_eq

def box27686_21_gram1829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1829_run0 0 0 1 10 (93538505663265) false).map Grid.toRows)
def box27686_21_gram1829_left : Option (Grid 12) := box27686_21_gram1829_leftRows.map Grid.ofRows
theorem box27686_21_gram1829_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1829_run0 0 0 1 10 (93538505663265) false = box27686_21_gram1829_left := by decide +kernel

def box27686_21_gram1829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1829_run0 0 0 1 10 (93538505663265) true).map Grid.toRows)
def box27686_21_gram1829_right : Option (Grid 12) := box27686_21_gram1829_rightRows.map Grid.ofRows
theorem box27686_21_gram1829_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1829_run0 0 0 1 10 (93538505663265) true = box27686_21_gram1829_right := by decide +kernel

def box27686_21_gram1830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1829_left.bind (run row27686Orientation.signs 4 0xa2878273807387a1))).map Grid.toRows)
def box27686_21_gram1830_run0 : Option (Grid 12) := box27686_21_gram1830_run0Rows.map Grid.ofRows
theorem box27686_21_gram1830_run0_eq : (box27686_21_gram1829_left.bind (run row27686Orientation.signs 4 0xa2878273807387a1)) = box27686_21_gram1830_run0 := by decide +kernel

theorem box27686_21_gram1830_run : box27686_21_gram1829_left.bind (run row27686Orientation.signs 4 0xa2878273807387a1) = box27686_21_gram1830_run0 :=
  box27686_21_gram1830_run0_eq

def box27686_21_gram1830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1830_run0 0 0 1 7 (-39435493881426) false).map Grid.toRows)
def box27686_21_gram1830_left : Option (Grid 12) := box27686_21_gram1830_leftRows.map Grid.ofRows
theorem box27686_21_gram1830_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1830_run0 0 0 1 7 (-39435493881426) false = box27686_21_gram1830_left := by decide +kernel

def box27686_21_gram1830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1830_run0 0 0 1 7 (-39435493881426) true).map Grid.toRows)
def box27686_21_gram1830_right : Option (Grid 12) := box27686_21_gram1830_rightRows.map Grid.ofRows
theorem box27686_21_gram1830_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1830_run0 0 0 1 7 (-39435493881426) true = box27686_21_gram1830_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
