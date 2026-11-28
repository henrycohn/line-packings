module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30502 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30502_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30502Pattern row30502Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box30502_15_start : Option (Grid 12) := box30502_15_startRows.map Grid.ofRows
theorem box30502_15_start_eq : (some (angleStart row30502Pattern row30502Cuts (209329421742506, 209698857649439))) = box30502_15_start := by decide +kernel

def box30502_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_start.bind (run row30502Orientation.signs 6 0x76929276a974b68250613260))).map Grid.toRows)
def box30502_15_gram0_run0 : Option (Grid 12) := box30502_15_gram0_run0Rows.map Grid.ofRows
theorem box30502_15_gram0_run0_eq : (box30502_15_start.bind (run row30502Orientation.signs 6 0x76929276a974b68250613260)) = box30502_15_gram0_run0 := by decide +kernel

theorem box30502_15_gram0_run : box30502_15_start.bind (run row30502Orientation.signs 6 0x76929276a974b68250613260) = box30502_15_gram0_run0 :=
  box30502_15_gram0_run0_eq

def box30502_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram0_run0 0 0 2 3 (113967486704656) false).map Grid.toRows)
def box30502_15_gram0_left : Option (Grid 12) := box30502_15_gram0_leftRows.map Grid.ofRows
theorem box30502_15_gram0_left_eq : splitChild? row30502Orientation.signs box30502_15_gram0_run0 0 0 2 3 (113967486704656) false = box30502_15_gram0_left := by decide +kernel

def box30502_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram0_run0 0 0 2 3 (113967486704656) true).map Grid.toRows)
def box30502_15_gram0_right : Option (Grid 12) := box30502_15_gram0_rightRows.map Grid.ofRows
theorem box30502_15_gram0_right_eq : splitChild? row30502Orientation.signs box30502_15_gram0_run0 0 0 2 3 (113967486704656) true = box30502_15_gram0_right := by decide +kernel

theorem box30502_15_gram1_run : box30502_15_gram0_left.bind (run row30502Orientation.signs 0 0x0) = box30502_15_gram0_left :=
  run_from_zero row30502Orientation.signs 0 box30502_15_gram0_left

def box30502_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram0_left 0 0 0 5 (133844419259796) false).map Grid.toRows)
def box30502_15_gram1_left : Option (Grid 12) := box30502_15_gram1_leftRows.map Grid.ofRows
theorem box30502_15_gram1_left_eq : splitChild? row30502Orientation.signs box30502_15_gram0_left 0 0 0 5 (133844419259796) false = box30502_15_gram1_left := by decide +kernel

def box30502_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram0_left 0 0 0 5 (133844419259796) true).map Grid.toRows)
def box30502_15_gram1_right : Option (Grid 12) := box30502_15_gram1_rightRows.map Grid.ofRows
theorem box30502_15_gram1_right_eq : splitChild? row30502Orientation.signs box30502_15_gram0_left 0 0 0 5 (133844419259796) true = box30502_15_gram1_right := by decide +kernel

theorem box30502_15_gram7_run : box30502_15_gram1_right.bind (run row30502Orientation.signs 0 0x0) = box30502_15_gram1_right :=
  run_from_zero row30502Orientation.signs 0 box30502_15_gram1_right

def box30502_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram1_right 0 0 2 3 (71921929329129) false).map Grid.toRows)
def box30502_15_gram7_left : Option (Grid 12) := box30502_15_gram7_leftRows.map Grid.ofRows
theorem box30502_15_gram7_left_eq : splitChild? row30502Orientation.signs box30502_15_gram1_right 0 0 2 3 (71921929329129) false = box30502_15_gram7_left := by decide +kernel

def box30502_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram1_right 0 0 2 3 (71921929329129) true).map Grid.toRows)
def box30502_15_gram7_right : Option (Grid 12) := box30502_15_gram7_rightRows.map Grid.ofRows
theorem box30502_15_gram7_right_eq : splitChild? row30502Orientation.signs box30502_15_gram1_right 0 0 2 3 (71921929329129) true = box30502_15_gram7_right := by decide +kernel

def box30502_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram7_right.bind (run row30502Orientation.signs 1 0x7032))).map Grid.toRows)
def box30502_15_gram9_run0 : Option (Grid 12) := box30502_15_gram9_run0Rows.map Grid.ofRows
theorem box30502_15_gram9_run0_eq : (box30502_15_gram7_right.bind (run row30502Orientation.signs 1 0x7032)) = box30502_15_gram9_run0 := by decide +kernel

theorem box30502_15_gram9_run : box30502_15_gram7_right.bind (run row30502Orientation.signs 1 0x7032) = box30502_15_gram9_run0 :=
  box30502_15_gram9_run0_eq

def box30502_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram9_run0 0 0 0 5 (171771638454617) false).map Grid.toRows)
def box30502_15_gram9_left : Option (Grid 12) := box30502_15_gram9_leftRows.map Grid.ofRows
theorem box30502_15_gram9_left_eq : splitChild? row30502Orientation.signs box30502_15_gram9_run0 0 0 0 5 (171771638454617) false = box30502_15_gram9_left := by decide +kernel

def box30502_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram9_run0 0 0 0 5 (171771638454617) true).map Grid.toRows)
def box30502_15_gram9_right : Option (Grid 12) := box30502_15_gram9_rightRows.map Grid.ofRows
theorem box30502_15_gram9_right_eq : splitChild? row30502Orientation.signs box30502_15_gram9_run0 0 0 0 5 (171771638454617) true = box30502_15_gram9_right := by decide +kernel

def box30502_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram9_right.bind (run row30502Orientation.signs 5 0x91757160216071206052))).map Grid.toRows)
def box30502_15_gram27_run0 : Option (Grid 12) := box30502_15_gram27_run0Rows.map Grid.ofRows
theorem box30502_15_gram27_run0_eq : (box30502_15_gram9_right.bind (run row30502Orientation.signs 5 0x91757160216071206052)) = box30502_15_gram27_run0 := by decide +kernel

theorem box30502_15_gram27_run : box30502_15_gram9_right.bind (run row30502Orientation.signs 5 0x91757160216071206052) = box30502_15_gram27_run0 :=
  box30502_15_gram27_run0_eq

def box30502_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram27_run0 0 0 2 3 (92944708016892) false).map Grid.toRows)
def box30502_15_gram27_left : Option (Grid 12) := box30502_15_gram27_leftRows.map Grid.ofRows
theorem box30502_15_gram27_left_eq : splitChild? row30502Orientation.signs box30502_15_gram27_run0 0 0 2 3 (92944708016892) false = box30502_15_gram27_left := by decide +kernel

def box30502_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram27_run0 0 0 2 3 (92944708016892) true).map Grid.toRows)
def box30502_15_gram27_right : Option (Grid 12) := box30502_15_gram27_rightRows.map Grid.ofRows
theorem box30502_15_gram27_right_eq : splitChild? row30502Orientation.signs box30502_15_gram27_run0 0 0 2 3 (92944708016892) true = box30502_15_gram27_right := by decide +kernel

def box30502_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram27_left.bind (run row30502Orientation.signs 2 0x71607032))).map Grid.toRows)
def box30502_15_gram28_run0 : Option (Grid 12) := box30502_15_gram28_run0Rows.map Grid.ofRows
theorem box30502_15_gram28_run0_eq : (box30502_15_gram27_left.bind (run row30502Orientation.signs 2 0x71607032)) = box30502_15_gram28_run0 := by decide +kernel

theorem box30502_15_gram28_run : box30502_15_gram27_left.bind (run row30502Orientation.signs 2 0x71607032) = box30502_15_gram28_run0 :=
  box30502_15_gram28_run0_eq

def box30502_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram28_run0 0 0 0 5 (190735248052028) false).map Grid.toRows)
def box30502_15_gram28_left : Option (Grid 12) := box30502_15_gram28_leftRows.map Grid.ofRows
theorem box30502_15_gram28_left_eq : splitChild? row30502Orientation.signs box30502_15_gram28_run0 0 0 0 5 (190735248052028) false = box30502_15_gram28_left := by decide +kernel

def box30502_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram28_run0 0 0 0 5 (190735248052028) true).map Grid.toRows)
def box30502_15_gram28_right : Option (Grid 12) := box30502_15_gram28_rightRows.map Grid.ofRows
theorem box30502_15_gram28_right_eq : splitChild? row30502Orientation.signs box30502_15_gram28_run0 0 0 0 5 (190735248052028) true = box30502_15_gram28_right := by decide +kernel

def box30502_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram28_right.bind (run row30502Orientation.signs 17 0x81b2b182b6218160812081939863216076203120917597536352b152605221505320))).map Grid.toRows)
def box30502_15_gram36_run0 : Option (Grid 12) := box30502_15_gram36_run0Rows.map Grid.ofRows
theorem box30502_15_gram36_run0_eq : (box30502_15_gram28_right.bind (run row30502Orientation.signs 17 0x81b2b182b6218160812081939863216076203120917597536352b152605221505320)) = box30502_15_gram36_run0 := by decide +kernel

theorem box30502_15_gram36_run : box30502_15_gram28_right.bind (run row30502Orientation.signs 17 0x81b2b182b6218160812081939863216076203120917597536352b152605221505320) = box30502_15_gram36_run0 :=
  box30502_15_gram36_run0_eq

def box30502_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram36_run0 0 0 2 3 (82433318673010) false).map Grid.toRows)
def box30502_15_gram36_left : Option (Grid 12) := box30502_15_gram36_leftRows.map Grid.ofRows
theorem box30502_15_gram36_left_eq : splitChild? row30502Orientation.signs box30502_15_gram36_run0 0 0 2 3 (82433318673010) false = box30502_15_gram36_left := by decide +kernel

def box30502_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram36_run0 0 0 2 3 (82433318673010) true).map Grid.toRows)
def box30502_15_gram36_right : Option (Grid 12) := box30502_15_gram36_rightRows.map Grid.ofRows
theorem box30502_15_gram36_right_eq : splitChild? row30502Orientation.signs box30502_15_gram36_run0 0 0 2 3 (82433318673010) true = box30502_15_gram36_right := by decide +kernel

def box30502_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram27_right.bind (run row30502Orientation.signs 3 0x819398323120))).map Grid.toRows)
def box30502_15_gram47_run0 : Option (Grid 12) := box30502_15_gram47_run0Rows.map Grid.ofRows
theorem box30502_15_gram47_run0_eq : (box30502_15_gram27_right.bind (run row30502Orientation.signs 3 0x819398323120)) = box30502_15_gram47_run0 := by decide +kernel

theorem box30502_15_gram47_run : box30502_15_gram27_right.bind (run row30502Orientation.signs 3 0x819398323120) = box30502_15_gram47_run0 :=
  box30502_15_gram47_run0_eq

def box30502_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram47_run0 0 0 0 5 (190735248052028) false).map Grid.toRows)
def box30502_15_gram47_left : Option (Grid 12) := box30502_15_gram47_leftRows.map Grid.ofRows
theorem box30502_15_gram47_left_eq : splitChild? row30502Orientation.signs box30502_15_gram47_run0 0 0 0 5 (190735248052028) false = box30502_15_gram47_left := by decide +kernel

def box30502_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram47_run0 0 0 0 5 (190735248052028) true).map Grid.toRows)
def box30502_15_gram47_right : Option (Grid 12) := box30502_15_gram47_rightRows.map Grid.ofRows
theorem box30502_15_gram47_right_eq : splitChild? row30502Orientation.signs box30502_15_gram47_run0 0 0 0 5 (190735248052028) true = box30502_15_gram47_right := by decide +kernel

def box30502_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram47_right.bind (run row30502Orientation.signs 6 0x21608120b082b05260522150))).map Grid.toRows)
def box30502_15_gram55_run0 : Option (Grid 12) := box30502_15_gram55_run0Rows.map Grid.ofRows
theorem box30502_15_gram55_run0_eq : (box30502_15_gram47_right.bind (run row30502Orientation.signs 6 0x21608120b082b05260522150)) = box30502_15_gram55_run0 := by decide +kernel

theorem box30502_15_gram55_run : box30502_15_gram47_right.bind (run row30502Orientation.signs 6 0x21608120b082b05260522150) = box30502_15_gram55_run0 :=
  box30502_15_gram55_run0_eq

def box30502_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram55_run0 0 0 2 3 (103456097360774) false).map Grid.toRows)
def box30502_15_gram55_left : Option (Grid 12) := box30502_15_gram55_leftRows.map Grid.ofRows
theorem box30502_15_gram55_left_eq : splitChild? row30502Orientation.signs box30502_15_gram55_run0 0 0 2 3 (103456097360774) false = box30502_15_gram55_left := by decide +kernel

def box30502_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram55_run0 0 0 2 3 (103456097360774) true).map Grid.toRows)
def box30502_15_gram55_right : Option (Grid 12) := box30502_15_gram55_rightRows.map Grid.ofRows
theorem box30502_15_gram55_right_eq : splitChild? row30502Orientation.signs box30502_15_gram55_run0 0 0 2 3 (103456097360774) true = box30502_15_gram55_right := by decide +kernel

def box30502_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram0_right.bind (run row30502Orientation.signs 3 0xb98698322130))).map Grid.toRows)
def box30502_15_gram62_run0 : Option (Grid 12) := box30502_15_gram62_run0Rows.map Grid.ofRows
theorem box30502_15_gram62_run0_eq : (box30502_15_gram0_right.bind (run row30502Orientation.signs 3 0xb98698322130)) = box30502_15_gram62_run0 := by decide +kernel

theorem box30502_15_gram62_run : box30502_15_gram0_right.bind (run row30502Orientation.signs 3 0xb98698322130) = box30502_15_gram62_run0 :=
  box30502_15_gram62_run0_eq

def box30502_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram62_run0 0 0 0 5 (133844419259796) false).map Grid.toRows)
def box30502_15_gram62_left : Option (Grid 12) := box30502_15_gram62_leftRows.map Grid.ofRows
theorem box30502_15_gram62_left_eq : splitChild? row30502Orientation.signs box30502_15_gram62_run0 0 0 0 5 (133844419259796) false = box30502_15_gram62_left := by decide +kernel

def box30502_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram62_run0 0 0 0 5 (133844419259796) true).map Grid.toRows)
def box30502_15_gram62_right : Option (Grid 12) := box30502_15_gram62_rightRows.map Grid.ofRows
theorem box30502_15_gram62_right_eq : splitChild? row30502Orientation.signs box30502_15_gram62_run0 0 0 0 5 (133844419259796) true = box30502_15_gram62_right := by decide +kernel

theorem box30502_15_gram64_run : box30502_15_gram62_right.bind (run row30502Orientation.signs 0 0x0) = box30502_15_gram62_right :=
  run_from_zero row30502Orientation.signs 0 box30502_15_gram62_right

def box30502_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram62_right 0 0 2 3 (156013044080183) false).map Grid.toRows)
def box30502_15_gram64_left : Option (Grid 12) := box30502_15_gram64_leftRows.map Grid.ofRows
theorem box30502_15_gram64_left_eq : splitChild? row30502Orientation.signs box30502_15_gram62_right 0 0 2 3 (156013044080183) false = box30502_15_gram64_left := by decide +kernel

def box30502_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram62_right 0 0 2 3 (156013044080183) true).map Grid.toRows)
def box30502_15_gram64_right : Option (Grid 12) := box30502_15_gram64_rightRows.map Grid.ofRows
theorem box30502_15_gram64_right_eq : splitChild? row30502Orientation.signs box30502_15_gram62_right 0 0 2 3 (156013044080183) true = box30502_15_gram64_right := by decide +kernel

def box30502_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram64_left.bind (run row30502Orientation.signs 1 0x9283))).map Grid.toRows)
def box30502_15_gram65_run0 : Option (Grid 12) := box30502_15_gram65_run0Rows.map Grid.ofRows
theorem box30502_15_gram65_run0_eq : (box30502_15_gram64_left.bind (run row30502Orientation.signs 1 0x9283)) = box30502_15_gram65_run0 := by decide +kernel

theorem box30502_15_gram65_run : box30502_15_gram64_left.bind (run row30502Orientation.signs 1 0x9283) = box30502_15_gram65_run0 :=
  box30502_15_gram65_run0_eq

def box30502_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram65_run0 0 0 0 5 (171771638454617) false).map Grid.toRows)
def box30502_15_gram65_left : Option (Grid 12) := box30502_15_gram65_leftRows.map Grid.ofRows
theorem box30502_15_gram65_left_eq : splitChild? row30502Orientation.signs box30502_15_gram65_run0 0 0 0 5 (171771638454617) false = box30502_15_gram65_left := by decide +kernel

def box30502_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram65_run0 0 0 0 5 (171771638454617) true).map Grid.toRows)
def box30502_15_gram65_right : Option (Grid 12) := box30502_15_gram65_rightRows.map Grid.ofRows
theorem box30502_15_gram65_right_eq : splitChild? row30502Orientation.signs box30502_15_gram65_run0 0 0 0 5 (171771638454617) true = box30502_15_gram65_right := by decide +kernel

def box30502_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram65_right.bind (run row30502Orientation.signs 3 0x216060522150))).map Grid.toRows)
def box30502_15_gram69_run0 : Option (Grid 12) := box30502_15_gram69_run0Rows.map Grid.ofRows
theorem box30502_15_gram69_run0_eq : (box30502_15_gram65_right.bind (run row30502Orientation.signs 3 0x216060522150)) = box30502_15_gram69_run0 := by decide +kernel

theorem box30502_15_gram69_run : box30502_15_gram65_right.bind (run row30502Orientation.signs 3 0x216060522150) = box30502_15_gram69_run0 :=
  box30502_15_gram69_run0_eq

def box30502_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram69_run0 0 0 2 3 (134990265392419) false).map Grid.toRows)
def box30502_15_gram69_left : Option (Grid 12) := box30502_15_gram69_leftRows.map Grid.ofRows
theorem box30502_15_gram69_left_eq : splitChild? row30502Orientation.signs box30502_15_gram69_run0 0 0 2 3 (134990265392419) false = box30502_15_gram69_left := by decide +kernel

def box30502_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram69_run0 0 0 2 3 (134990265392419) true).map Grid.toRows)
def box30502_15_gram69_right : Option (Grid 12) := box30502_15_gram69_rightRows.map Grid.ofRows
theorem box30502_15_gram69_right_eq : splitChild? row30502Orientation.signs box30502_15_gram69_run0 0 0 2 3 (134990265392419) true = box30502_15_gram69_right := by decide +kernel

def box30502_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_15_gram69_left.bind (run row30502Orientation.signs 5 0x81939175712070323120))).map Grid.toRows)
def box30502_15_gram70_run0 : Option (Grid 12) := box30502_15_gram70_run0Rows.map Grid.ofRows
theorem box30502_15_gram70_run0_eq : (box30502_15_gram69_left.bind (run row30502Orientation.signs 5 0x81939175712070323120)) = box30502_15_gram70_run0 := by decide +kernel

theorem box30502_15_gram70_run : box30502_15_gram69_left.bind (run row30502Orientation.signs 5 0x81939175712070323120) = box30502_15_gram70_run0 :=
  box30502_15_gram70_run0_eq

def box30502_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram70_run0 0 0 0 5 (190735248052028) false).map Grid.toRows)
def box30502_15_gram70_left : Option (Grid 12) := box30502_15_gram70_leftRows.map Grid.ofRows
theorem box30502_15_gram70_left_eq : splitChild? row30502Orientation.signs box30502_15_gram70_run0 0 0 0 5 (190735248052028) false = box30502_15_gram70_left := by decide +kernel

def box30502_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_15_gram70_run0 0 0 0 5 (190735248052028) true).map Grid.toRows)
def box30502_15_gram70_right : Option (Grid 12) := box30502_15_gram70_rightRows.map Grid.ofRows
theorem box30502_15_gram70_right_eq : splitChild? row30502Orientation.signs box30502_15_gram70_run0 0 0 0 5 (190735248052028) true = box30502_15_gram70_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
