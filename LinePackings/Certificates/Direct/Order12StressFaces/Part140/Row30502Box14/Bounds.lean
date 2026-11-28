module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30502 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30502_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30502Pattern row30502Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box30502_14_start : Option (Grid 12) := box30502_14_startRows.map Grid.ofRows
theorem box30502_14_start_eq : (some (angleStart row30502Pattern row30502Cuts (208959985835573, 209329421742506))) = box30502_14_start := by decide +kernel

def box30502_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_start.bind (run row30502Orientation.signs 6 0x769232979276a974b6825061))).map Grid.toRows)
def box30502_14_gram0_run0 : Option (Grid 12) := box30502_14_gram0_run0Rows.map Grid.ofRows
theorem box30502_14_gram0_run0_eq : (box30502_14_start.bind (run row30502Orientation.signs 6 0x769232979276a974b6825061)) = box30502_14_gram0_run0 := by decide +kernel

theorem box30502_14_gram0_run : box30502_14_start.bind (run row30502Orientation.signs 6 0x769232979276a974b6825061) = box30502_14_gram0_run0 :=
  box30502_14_gram0_run0_eq

def box30502_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram0_run0 0 0 2 3 (113890835932555) false).map Grid.toRows)
def box30502_14_gram0_left : Option (Grid 12) := box30502_14_gram0_leftRows.map Grid.ofRows
theorem box30502_14_gram0_left_eq : splitChild? row30502Orientation.signs box30502_14_gram0_run0 0 0 2 3 (113890835932555) false = box30502_14_gram0_left := by decide +kernel

def box30502_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram0_run0 0 0 2 3 (113890835932555) true).map Grid.toRows)
def box30502_14_gram0_right : Option (Grid 12) := box30502_14_gram0_rightRows.map Grid.ofRows
theorem box30502_14_gram0_right_eq : splitChild? row30502Orientation.signs box30502_14_gram0_run0 0 0 2 3 (113890835932555) true = box30502_14_gram0_right := by decide +kernel

theorem box30502_14_gram1_run : box30502_14_gram0_left.bind (run row30502Orientation.signs 0 0x0) = box30502_14_gram0_left :=
  run_from_zero row30502Orientation.signs 0 box30502_14_gram0_left

def box30502_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram0_left 0 0 0 5 (133202044065256) false).map Grid.toRows)
def box30502_14_gram1_left : Option (Grid 12) := box30502_14_gram1_leftRows.map Grid.ofRows
theorem box30502_14_gram1_left_eq : splitChild? row30502Orientation.signs box30502_14_gram0_left 0 0 0 5 (133202044065256) false = box30502_14_gram1_left := by decide +kernel

def box30502_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram0_left 0 0 0 5 (133202044065256) true).map Grid.toRows)
def box30502_14_gram1_right : Option (Grid 12) := box30502_14_gram1_rightRows.map Grid.ofRows
theorem box30502_14_gram1_right_eq : splitChild? row30502Orientation.signs box30502_14_gram0_left 0 0 0 5 (133202044065256) true = box30502_14_gram1_right := by decide +kernel

theorem box30502_14_gram7_run : box30502_14_gram1_right.bind (run row30502Orientation.signs 0 0x0) = box30502_14_gram1_right :=
  run_from_zero row30502Orientation.signs 0 box30502_14_gram1_right

def box30502_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram1_right 0 0 2 3 (71334599095632) false).map Grid.toRows)
def box30502_14_gram7_left : Option (Grid 12) := box30502_14_gram7_leftRows.map Grid.ofRows
theorem box30502_14_gram7_left_eq : splitChild? row30502Orientation.signs box30502_14_gram1_right 0 0 2 3 (71334599095632) false = box30502_14_gram7_left := by decide +kernel

def box30502_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram1_right 0 0 2 3 (71334599095632) true).map Grid.toRows)
def box30502_14_gram7_right : Option (Grid 12) := box30502_14_gram7_rightRows.map Grid.ofRows
theorem box30502_14_gram7_right_eq : splitChild? row30502Orientation.signs box30502_14_gram1_right 0 0 2 3 (71334599095632) true = box30502_14_gram7_right := by decide +kernel

def box30502_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_gram7_right.bind (run row30502Orientation.signs 1 0x7032))).map Grid.toRows)
def box30502_14_gram9_run0 : Option (Grid 12) := box30502_14_gram9_run0Rows.map Grid.ofRows
theorem box30502_14_gram9_run0_eq : (box30502_14_gram7_right.bind (run row30502Orientation.signs 1 0x7032)) = box30502_14_gram9_run0 := by decide +kernel

theorem box30502_14_gram9_run : box30502_14_gram7_right.bind (run row30502Orientation.signs 1 0x7032) = box30502_14_gram9_run0 :=
  box30502_14_gram9_run0_eq

def box30502_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram9_run0 0 0 0 5 (171265732903881) false).map Grid.toRows)
def box30502_14_gram9_left : Option (Grid 12) := box30502_14_gram9_leftRows.map Grid.ofRows
theorem box30502_14_gram9_left_eq : splitChild? row30502Orientation.signs box30502_14_gram9_run0 0 0 0 5 (171265732903881) false = box30502_14_gram9_left := by decide +kernel

def box30502_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram9_run0 0 0 0 5 (171265732903881) true).map Grid.toRows)
def box30502_14_gram9_right : Option (Grid 12) := box30502_14_gram9_rightRows.map Grid.ofRows
theorem box30502_14_gram9_right_eq : splitChild? row30502Orientation.signs box30502_14_gram9_run0 0 0 0 5 (171265732903881) true = box30502_14_gram9_right := by decide +kernel

def box30502_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_gram9_right.bind (run row30502Orientation.signs 6 0x917571602160712060522150))).map Grid.toRows)
def box30502_14_gram25_run0 : Option (Grid 12) := box30502_14_gram25_run0Rows.map Grid.ofRows
theorem box30502_14_gram25_run0_eq : (box30502_14_gram9_right.bind (run row30502Orientation.signs 6 0x917571602160712060522150)) = box30502_14_gram25_run0 := by decide +kernel

theorem box30502_14_gram25_run : box30502_14_gram9_right.bind (run row30502Orientation.signs 6 0x917571602160712060522150) = box30502_14_gram25_run0 :=
  box30502_14_gram25_run0_eq

def box30502_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram25_run0 0 0 2 3 (92612717514093) false).map Grid.toRows)
def box30502_14_gram25_left : Option (Grid 12) := box30502_14_gram25_leftRows.map Grid.ofRows
theorem box30502_14_gram25_left_eq : splitChild? row30502Orientation.signs box30502_14_gram25_run0 0 0 2 3 (92612717514093) false = box30502_14_gram25_left := by decide +kernel

def box30502_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram25_run0 0 0 2 3 (92612717514093) true).map Grid.toRows)
def box30502_14_gram25_right : Option (Grid 12) := box30502_14_gram25_rightRows.map Grid.ofRows
theorem box30502_14_gram25_right_eq : splitChild? row30502Orientation.signs box30502_14_gram25_run0 0 0 2 3 (92612717514093) true = box30502_14_gram25_right := by decide +kernel

def box30502_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_gram25_left.bind (run row30502Orientation.signs 1 0x7120))).map Grid.toRows)
def box30502_14_gram26_run0 : Option (Grid 12) := box30502_14_gram26_run0Rows.map Grid.ofRows
theorem box30502_14_gram26_run0_eq : (box30502_14_gram25_left.bind (run row30502Orientation.signs 1 0x7120)) = box30502_14_gram26_run0 := by decide +kernel

theorem box30502_14_gram26_run : box30502_14_gram25_left.bind (run row30502Orientation.signs 1 0x7120) = box30502_14_gram26_run0 :=
  box30502_14_gram26_run0_eq

def box30502_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram26_run0 0 0 0 5 (190297577323193) false).map Grid.toRows)
def box30502_14_gram26_left : Option (Grid 12) := box30502_14_gram26_leftRows.map Grid.ofRows
theorem box30502_14_gram26_left_eq : splitChild? row30502Orientation.signs box30502_14_gram26_run0 0 0 0 5 (190297577323193) false = box30502_14_gram26_left := by decide +kernel

def box30502_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram26_run0 0 0 0 5 (190297577323193) true).map Grid.toRows)
def box30502_14_gram26_right : Option (Grid 12) := box30502_14_gram26_rightRows.map Grid.ofRows
theorem box30502_14_gram26_right_eq : splitChild? row30502Orientation.signs box30502_14_gram26_run0 0 0 0 5 (190297577323193) true = box30502_14_gram26_right := by decide +kernel

def box30502_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_gram25_right.bind (run row30502Orientation.signs 3 0x819398323120))).map Grid.toRows)
def box30502_14_gram41_run0 : Option (Grid 12) := box30502_14_gram41_run0Rows.map Grid.ofRows
theorem box30502_14_gram41_run0_eq : (box30502_14_gram25_right.bind (run row30502Orientation.signs 3 0x819398323120)) = box30502_14_gram41_run0 := by decide +kernel

theorem box30502_14_gram41_run : box30502_14_gram25_right.bind (run row30502Orientation.signs 3 0x819398323120) = box30502_14_gram41_run0 :=
  box30502_14_gram41_run0_eq

def box30502_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram41_run0 0 0 0 5 (190297577323193) false).map Grid.toRows)
def box30502_14_gram41_left : Option (Grid 12) := box30502_14_gram41_leftRows.map Grid.ofRows
theorem box30502_14_gram41_left_eq : splitChild? row30502Orientation.signs box30502_14_gram41_run0 0 0 0 5 (190297577323193) false = box30502_14_gram41_left := by decide +kernel

def box30502_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram41_run0 0 0 0 5 (190297577323193) true).map Grid.toRows)
def box30502_14_gram41_right : Option (Grid 12) := box30502_14_gram41_rightRows.map Grid.ofRows
theorem box30502_14_gram41_right_eq : splitChild? row30502Orientation.signs box30502_14_gram41_run0 0 0 0 5 (190297577323193) true = box30502_14_gram41_right := by decide +kernel

def box30502_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_gram0_right.bind (run row30502Orientation.signs 3 0xb98698322130))).map Grid.toRows)
def box30502_14_gram56_run0 : Option (Grid 12) := box30502_14_gram56_run0Rows.map Grid.ofRows
theorem box30502_14_gram56_run0_eq : (box30502_14_gram0_right.bind (run row30502Orientation.signs 3 0xb98698322130)) = box30502_14_gram56_run0 := by decide +kernel

theorem box30502_14_gram56_run : box30502_14_gram0_right.bind (run row30502Orientation.signs 3 0xb98698322130) = box30502_14_gram56_run0 :=
  box30502_14_gram56_run0_eq

def box30502_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram56_run0 0 0 0 5 (133202044065256) false).map Grid.toRows)
def box30502_14_gram56_left : Option (Grid 12) := box30502_14_gram56_leftRows.map Grid.ofRows
theorem box30502_14_gram56_left_eq : splitChild? row30502Orientation.signs box30502_14_gram56_run0 0 0 0 5 (133202044065256) false = box30502_14_gram56_left := by decide +kernel

def box30502_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram56_run0 0 0 0 5 (133202044065256) true).map Grid.toRows)
def box30502_14_gram56_right : Option (Grid 12) := box30502_14_gram56_rightRows.map Grid.ofRows
theorem box30502_14_gram56_right_eq : splitChild? row30502Orientation.signs box30502_14_gram56_run0 0 0 0 5 (133202044065256) true = box30502_14_gram56_right := by decide +kernel

theorem box30502_14_gram58_run : box30502_14_gram56_right.bind (run row30502Orientation.signs 0 0x0) = box30502_14_gram56_right :=
  run_from_zero row30502Orientation.signs 0 box30502_14_gram56_right

def box30502_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram56_right 0 0 2 3 (156447072769477) false).map Grid.toRows)
def box30502_14_gram58_left : Option (Grid 12) := box30502_14_gram58_leftRows.map Grid.ofRows
theorem box30502_14_gram58_left_eq : splitChild? row30502Orientation.signs box30502_14_gram56_right 0 0 2 3 (156447072769477) false = box30502_14_gram58_left := by decide +kernel

def box30502_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram56_right 0 0 2 3 (156447072769477) true).map Grid.toRows)
def box30502_14_gram58_right : Option (Grid 12) := box30502_14_gram58_rightRows.map Grid.ofRows
theorem box30502_14_gram58_right_eq : splitChild? row30502Orientation.signs box30502_14_gram56_right 0 0 2 3 (156447072769477) true = box30502_14_gram58_right := by decide +kernel

theorem box30502_14_gram59_run : box30502_14_gram58_left.bind (run row30502Orientation.signs 0 0x0) = box30502_14_gram58_left :=
  run_from_zero row30502Orientation.signs 0 box30502_14_gram58_left

def box30502_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram58_left 0 0 0 5 (171265732903881) false).map Grid.toRows)
def box30502_14_gram59_left : Option (Grid 12) := box30502_14_gram59_leftRows.map Grid.ofRows
theorem box30502_14_gram59_left_eq : splitChild? row30502Orientation.signs box30502_14_gram58_left 0 0 0 5 (171265732903881) false = box30502_14_gram59_left := by decide +kernel

def box30502_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram58_left 0 0 0 5 (171265732903881) true).map Grid.toRows)
def box30502_14_gram59_right : Option (Grid 12) := box30502_14_gram59_rightRows.map Grid.ofRows
theorem box30502_14_gram59_right_eq : splitChild? row30502Orientation.signs box30502_14_gram58_left 0 0 0 5 (171265732903881) true = box30502_14_gram59_right := by decide +kernel

def box30502_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_gram59_right.bind (run row30502Orientation.signs 3 0x216060522150))).map Grid.toRows)
def box30502_14_gram63_run0 : Option (Grid 12) := box30502_14_gram63_run0Rows.map Grid.ofRows
theorem box30502_14_gram63_run0_eq : (box30502_14_gram59_right.bind (run row30502Orientation.signs 3 0x216060522150)) = box30502_14_gram63_run0 := by decide +kernel

theorem box30502_14_gram63_run : box30502_14_gram59_right.bind (run row30502Orientation.signs 3 0x216060522150) = box30502_14_gram63_run0 :=
  box30502_14_gram63_run0_eq

def box30502_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram63_run0 0 0 2 3 (135168954351016) false).map Grid.toRows)
def box30502_14_gram63_left : Option (Grid 12) := box30502_14_gram63_leftRows.map Grid.ofRows
theorem box30502_14_gram63_left_eq : splitChild? row30502Orientation.signs box30502_14_gram63_run0 0 0 2 3 (135168954351016) false = box30502_14_gram63_left := by decide +kernel

def box30502_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram63_run0 0 0 2 3 (135168954351016) true).map Grid.toRows)
def box30502_14_gram63_right : Option (Grid 12) := box30502_14_gram63_rightRows.map Grid.ofRows
theorem box30502_14_gram63_right_eq : splitChild? row30502Orientation.signs box30502_14_gram63_run0 0 0 2 3 (135168954351016) true = box30502_14_gram63_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
