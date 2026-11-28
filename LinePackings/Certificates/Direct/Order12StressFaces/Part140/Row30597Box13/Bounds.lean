module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30597 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30597_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30597Pattern row30597Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box30597_13_start : Option (Grid 12) := box30597_13_startRows.map Grid.ofRows
theorem box30597_13_start_eq : (some (angleStart row30597Pattern row30597Cuts (208590549928640, 208959985835573))) = box30597_13_start := by decide +kernel

def box30597_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_start.bind (run row30597Orientation.signs 6 0xa675a1752175a7b2b7a2b062))).map Grid.toRows)
def box30597_13_gram0_run0 : Option (Grid 12) := box30597_13_gram0_run0Rows.map Grid.ofRows
theorem box30597_13_gram0_run0_eq : (box30597_13_start.bind (run row30597Orientation.signs 6 0xa675a1752175a7b2b7a2b062)) = box30597_13_gram0_run0 := by decide +kernel

theorem box30597_13_gram0_run : box30597_13_start.bind (run row30597Orientation.signs 6 0xa675a1752175a7b2b7a2b062) = box30597_13_gram0_run0 :=
  box30597_13_gram0_run0_eq

def box30597_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram0_run0 0 0 1 10 (144059943328807) false).map Grid.toRows)
def box30597_13_gram0_left : Option (Grid 12) := box30597_13_gram0_leftRows.map Grid.ofRows
theorem box30597_13_gram0_left_eq : splitChild? row30597Orientation.signs box30597_13_gram0_run0 0 0 1 10 (144059943328807) false = box30597_13_gram0_left := by decide +kernel

def box30597_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram0_run0 0 0 1 10 (144059943328807) true).map Grid.toRows)
def box30597_13_gram0_right : Option (Grid 12) := box30597_13_gram0_rightRows.map Grid.ofRows
theorem box30597_13_gram0_right_eq : splitChild? row30597Orientation.signs box30597_13_gram0_run0 0 0 1 10 (144059943328807) true = box30597_13_gram0_right := by decide +kernel

def box30597_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051))).map Grid.toRows)
def box30597_13_gram1_run0 : Option (Grid 12) := box30597_13_gram1_run0Rows.map Grid.ofRows
theorem box30597_13_gram1_run0_eq : (box30597_13_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051)) = box30597_13_gram1_run0 := by decide +kernel

theorem box30597_13_gram1_run : box30597_13_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051) = box30597_13_gram1_run0 :=
  box30597_13_gram1_run0_eq

def box30597_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram1_run0 0 0 1 2 (115588384889972) false).map Grid.toRows)
def box30597_13_gram1_left : Option (Grid 12) := box30597_13_gram1_leftRows.map Grid.ofRows
theorem box30597_13_gram1_left_eq : splitChild? row30597Orientation.signs box30597_13_gram1_run0 0 0 1 2 (115588384889972) false = box30597_13_gram1_left := by decide +kernel

def box30597_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram1_run0 0 0 1 2 (115588384889972) true).map Grid.toRows)
def box30597_13_gram1_right : Option (Grid 12) := box30597_13_gram1_rightRows.map Grid.ofRows
theorem box30597_13_gram1_right_eq : splitChild? row30597Orientation.signs box30597_13_gram1_run0 0 0 1 2 (115588384889972) true = box30597_13_gram1_right := by decide +kernel

def box30597_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram1_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
def box30597_13_gram3_run0 : Option (Grid 12) := box30597_13_gram3_run0Rows.map Grid.ofRows
theorem box30597_13_gram3_run0_eq : (box30597_13_gram1_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_13_gram3_run0 := by decide +kernel

theorem box30597_13_gram3_run : box30597_13_gram1_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_13_gram3_run0 :=
  box30597_13_gram3_run0_eq

def box30597_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram3_run0 0 0 1 10 (111609922075424) false).map Grid.toRows)
def box30597_13_gram3_left : Option (Grid 12) := box30597_13_gram3_leftRows.map Grid.ofRows
theorem box30597_13_gram3_left_eq : splitChild? row30597Orientation.signs box30597_13_gram3_run0 0 0 1 10 (111609922075424) false = box30597_13_gram3_left := by decide +kernel

def box30597_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram3_run0 0 0 1 10 (111609922075424) true).map Grid.toRows)
def box30597_13_gram3_right : Option (Grid 12) := box30597_13_gram3_rightRows.map Grid.ofRows
theorem box30597_13_gram3_right_eq : splitChild? row30597Orientation.signs box30597_13_gram3_run0 0 0 1 10 (111609922075424) true = box30597_13_gram3_right := by decide +kernel

def box30597_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram0_right.bind (run row30597Orientation.signs 2 0x81a5a451))).map Grid.toRows)
def box30597_13_gram36_run0 : Option (Grid 12) := box30597_13_gram36_run0Rows.map Grid.ofRows
theorem box30597_13_gram36_run0_eq : (box30597_13_gram0_right.bind (run row30597Orientation.signs 2 0x81a5a451)) = box30597_13_gram36_run0 := by decide +kernel

theorem box30597_13_gram36_run : box30597_13_gram0_right.bind (run row30597Orientation.signs 2 0x81a5a451) = box30597_13_gram36_run0 :=
  box30597_13_gram36_run0_eq

def box30597_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram36_run0 0 0 1 2 (112376880799928) false).map Grid.toRows)
def box30597_13_gram36_left : Option (Grid 12) := box30597_13_gram36_leftRows.map Grid.ofRows
theorem box30597_13_gram36_left_eq : splitChild? row30597Orientation.signs box30597_13_gram36_run0 0 0 1 2 (112376880799928) false = box30597_13_gram36_left := by decide +kernel

def box30597_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram36_run0 0 0 1 2 (112376880799928) true).map Grid.toRows)
def box30597_13_gram36_right : Option (Grid 12) := box30597_13_gram36_rightRows.map Grid.ofRows
theorem box30597_13_gram36_right_eq : splitChild? row30597Orientation.signs box30597_13_gram36_run0 0 0 1 2 (112376880799928) true = box30597_13_gram36_right := by decide +kernel

def box30597_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram36_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
def box30597_13_gram44_run0 : Option (Grid 12) := box30597_13_gram44_run0Rows.map Grid.ofRows
theorem box30597_13_gram44_run0_eq : (box30597_13_gram36_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_13_gram44_run0 := by decide +kernel

theorem box30597_13_gram44_run : box30597_13_gram36_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_13_gram44_run0 :=
  box30597_13_gram44_run0_eq

def box30597_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram44_run0 0 0 1 10 (176509964582190) false).map Grid.toRows)
def box30597_13_gram44_left : Option (Grid 12) := box30597_13_gram44_leftRows.map Grid.ofRows
theorem box30597_13_gram44_left_eq : splitChild? row30597Orientation.signs box30597_13_gram44_run0 0 0 1 10 (176509964582190) false = box30597_13_gram44_left := by decide +kernel

def box30597_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram44_run0 0 0 1 10 (176509964582190) true).map Grid.toRows)
def box30597_13_gram44_right : Option (Grid 12) := box30597_13_gram44_rightRows.map Grid.ofRows
theorem box30597_13_gram44_right_eq : splitChild? row30597Orientation.signs box30597_13_gram44_run0 0 0 1 10 (176509964582190) true = box30597_13_gram44_right := by decide +kernel

theorem box30597_13_gram66_run : box30597_13_gram44_right.bind (run row30597Orientation.signs 0 0x0) = box30597_13_gram44_right :=
  run_from_zero row30597Orientation.signs 0 box30597_13_gram44_right

def box30597_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram44_right 0 0 1 2 (140484771221932) false).map Grid.toRows)
def box30597_13_gram66_left : Option (Grid 12) := box30597_13_gram66_leftRows.map Grid.ofRows
theorem box30597_13_gram66_left_eq : splitChild? row30597Orientation.signs box30597_13_gram44_right 0 0 1 2 (140484771221932) false = box30597_13_gram66_left := by decide +kernel

def box30597_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram44_right 0 0 1 2 (140484771221932) true).map Grid.toRows)
def box30597_13_gram66_right : Option (Grid 12) := box30597_13_gram66_rightRows.map Grid.ofRows
theorem box30597_13_gram66_right_eq : splitChild? row30597Orientation.signs box30597_13_gram44_right 0 0 1 2 (140484771221932) true = box30597_13_gram66_right := by decide +kernel

def box30597_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram66_left.bind (run row30597Orientation.signs 3 0x645254717152))).map Grid.toRows)
def box30597_13_gram67_run0 : Option (Grid 12) := box30597_13_gram67_run0Rows.map Grid.ofRows
theorem box30597_13_gram67_run0_eq : (box30597_13_gram66_left.bind (run row30597Orientation.signs 3 0x645254717152)) = box30597_13_gram67_run0 := by decide +kernel

theorem box30597_13_gram67_run : box30597_13_gram66_left.bind (run row30597Orientation.signs 3 0x645254717152) = box30597_13_gram67_run0 :=
  box30597_13_gram67_run0_eq

def box30597_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram67_run0 0 0 1 10 (192734975208881) false).map Grid.toRows)
def box30597_13_gram67_left : Option (Grid 12) := box30597_13_gram67_leftRows.map Grid.ofRows
theorem box30597_13_gram67_left_eq : splitChild? row30597Orientation.signs box30597_13_gram67_run0 0 0 1 10 (192734975208881) false = box30597_13_gram67_left := by decide +kernel

def box30597_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram67_run0 0 0 1 10 (192734975208881) true).map Grid.toRows)
def box30597_13_gram67_right : Option (Grid 12) := box30597_13_gram67_rightRows.map Grid.ofRows
theorem box30597_13_gram67_right_eq : splitChild? row30597Orientation.signs box30597_13_gram67_run0 0 0 1 10 (192734975208881) true = box30597_13_gram67_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
