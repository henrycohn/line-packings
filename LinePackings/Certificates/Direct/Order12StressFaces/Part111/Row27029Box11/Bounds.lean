module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27029 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27029_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27029Pattern row27029Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box27029_11_start : Option (Grid 12) := box27029_11_startRows.map Grid.ofRows
theorem box27029_11_start_eq : (some (angleStart row27029Pattern row27029Cuts (207851678114774, 208221114021707))) = box27029_11_start := by decide +kernel

def box27029_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_start.bind (run row27029Orientation.signs 10 0x5410502121503210a0515021a3b5b35270528271))).map Grid.toRows)
def box27029_11_gram0_run0 : Option (Grid 12) := box27029_11_gram0_run0Rows.map Grid.ofRows
theorem box27029_11_gram0_run0_eq : (box27029_11_start.bind (run row27029Orientation.signs 10 0x5410502121503210a0515021a3b5b35270528271)) = box27029_11_gram0_run0 := by decide +kernel

theorem box27029_11_gram0_run : box27029_11_start.bind (run row27029Orientation.signs 10 0x5410502121503210a0515021a3b5b35270528271) = box27029_11_gram0_run0 :=
  box27029_11_gram0_run0_eq

def box27029_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram0_run0 0 0 1 11 (123895734610638) false).map Grid.toRows)
def box27029_11_gram0_left : Option (Grid 12) := box27029_11_gram0_leftRows.map Grid.ofRows
theorem box27029_11_gram0_left_eq : splitChild? row27029Orientation.signs box27029_11_gram0_run0 0 0 1 11 (123895734610638) false = box27029_11_gram0_left := by decide +kernel

def box27029_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram0_run0 0 0 1 11 (123895734610638) true).map Grid.toRows)
def box27029_11_gram0_right : Option (Grid 12) := box27029_11_gram0_rightRows.map Grid.ofRows
theorem box27029_11_gram0_right_eq : splitChild? row27029Orientation.signs box27029_11_gram0_run0 0 0 1 11 (123895734610638) true = box27029_11_gram0_right := by decide +kernel

def box27029_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5))).map Grid.toRows)
def box27029_11_gram1_run0 : Option (Grid 12) := box27029_11_gram1_run0Rows.map Grid.ofRows
theorem box27029_11_gram1_run0_eq : (box27029_11_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5)) = box27029_11_gram1_run0 := by decide +kernel

theorem box27029_11_gram1_run : box27029_11_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5) = box27029_11_gram1_run0 :=
  box27029_11_gram1_run0_eq

def box27029_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram1_run0 0 0 3 11 (-97617380831736) false).map Grid.toRows)
def box27029_11_gram1_left : Option (Grid 12) := box27029_11_gram1_leftRows.map Grid.ofRows
theorem box27029_11_gram1_left_eq : splitChild? row27029Orientation.signs box27029_11_gram1_run0 0 0 3 11 (-97617380831736) false = box27029_11_gram1_left := by decide +kernel

def box27029_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram1_run0 0 0 3 11 (-97617380831736) true).map Grid.toRows)
def box27029_11_gram1_right : Option (Grid 12) := box27029_11_gram1_rightRows.map Grid.ofRows
theorem box27029_11_gram1_right_eq : splitChild? row27029Orientation.signs box27029_11_gram1_run0 0 0 3 11 (-97617380831736) true = box27029_11_gram1_right := by decide +kernel

theorem box27029_11_gram11_run : box27029_11_gram1_right.bind (run row27029Orientation.signs 0 0x0) = box27029_11_gram1_right :=
  run_from_zero row27029Orientation.signs 0 box27029_11_gram1_right

def box27029_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram1_right 0 0 1 11 (81733044905104) false).map Grid.toRows)
def box27029_11_gram11_left : Option (Grid 12) := box27029_11_gram11_leftRows.map Grid.ofRows
theorem box27029_11_gram11_left_eq : splitChild? row27029Orientation.signs box27029_11_gram1_right 0 0 1 11 (81733044905104) false = box27029_11_gram11_left := by decide +kernel

def box27029_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram1_right 0 0 1 11 (81733044905104) true).map Grid.toRows)
def box27029_11_gram11_right : Option (Grid 12) := box27029_11_gram11_rightRows.map Grid.ofRows
theorem box27029_11_gram11_right_eq : splitChild? row27029Orientation.signs box27029_11_gram1_right 0 0 1 11 (81733044905104) true = box27029_11_gram11_right := by decide +kernel

def box27029_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram11_right.bind (run row27029Orientation.signs 1 0xb051))).map Grid.toRows)
def box27029_11_gram17_run0 : Option (Grid 12) := box27029_11_gram17_run0Rows.map Grid.ofRows
theorem box27029_11_gram17_run0_eq : (box27029_11_gram11_right.bind (run row27029Orientation.signs 1 0xb051)) = box27029_11_gram17_run0 := by decide +kernel

theorem box27029_11_gram17_run : box27029_11_gram11_right.bind (run row27029Orientation.signs 1 0xb051) = box27029_11_gram17_run0 :=
  box27029_11_gram17_run0_eq

def box27029_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram17_run0 0 0 3 11 (-61556675618417) false).map Grid.toRows)
def box27029_11_gram17_left : Option (Grid 12) := box27029_11_gram17_leftRows.map Grid.ofRows
theorem box27029_11_gram17_left_eq : splitChild? row27029Orientation.signs box27029_11_gram17_run0 0 0 3 11 (-61556675618417) false = box27029_11_gram17_left := by decide +kernel

def box27029_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram17_run0 0 0 3 11 (-61556675618417) true).map Grid.toRows)
def box27029_11_gram17_right : Option (Grid 12) := box27029_11_gram17_rightRows.map Grid.ofRows
theorem box27029_11_gram17_right_eq : splitChild? row27029Orientation.signs box27029_11_gram17_run0 0 0 3 11 (-61556675618417) true = box27029_11_gram17_right := by decide +kernel

def box27029_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram0_right.bind (run row27029Orientation.signs 3 0x61b5b781b351))).map Grid.toRows)
def box27029_11_gram58_run0 : Option (Grid 12) := box27029_11_gram58_run0Rows.map Grid.ofRows
theorem box27029_11_gram58_run0_eq : (box27029_11_gram0_right.bind (run row27029Orientation.signs 3 0x61b5b781b351)) = box27029_11_gram58_run0 := by decide +kernel

theorem box27029_11_gram58_run : box27029_11_gram0_right.bind (run row27029Orientation.signs 3 0x61b5b781b351) = box27029_11_gram58_run0 :=
  box27029_11_gram58_run0_eq

def box27029_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram58_run0 0 0 3 11 (-75706738098558) false).map Grid.toRows)
def box27029_11_gram58_left : Option (Grid 12) := box27029_11_gram58_leftRows.map Grid.ofRows
theorem box27029_11_gram58_left_eq : splitChild? row27029Orientation.signs box27029_11_gram58_run0 0 0 3 11 (-75706738098558) false = box27029_11_gram58_left := by decide +kernel

def box27029_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram58_run0 0 0 3 11 (-75706738098558) true).map Grid.toRows)
def box27029_11_gram58_right : Option (Grid 12) := box27029_11_gram58_rightRows.map Grid.ofRows
theorem box27029_11_gram58_right_eq : splitChild? row27029Orientation.signs box27029_11_gram58_run0 0 0 3 11 (-75706738098558) true = box27029_11_gram58_right := by decide +kernel

theorem box27029_11_gram60_run : box27029_11_gram58_right.bind (run row27029Orientation.signs 0 0x0) = box27029_11_gram58_right :=
  run_from_zero row27029Orientation.signs 0 box27029_11_gram58_right

def box27029_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram58_right 0 0 1 11 (166058424316172) false).map Grid.toRows)
def box27029_11_gram60_left : Option (Grid 12) := box27029_11_gram60_leftRows.map Grid.ofRows
theorem box27029_11_gram60_left_eq : splitChild? row27029Orientation.signs box27029_11_gram58_right 0 0 1 11 (166058424316172) false = box27029_11_gram60_left := by decide +kernel

def box27029_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram58_right 0 0 1 11 (166058424316172) true).map Grid.toRows)
def box27029_11_gram60_right : Option (Grid 12) := box27029_11_gram60_rightRows.map Grid.ofRows
theorem box27029_11_gram60_right_eq : splitChild? row27029Orientation.signs box27029_11_gram58_right 0 0 1 11 (166058424316172) true = box27029_11_gram60_right := by decide +kernel

def box27029_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram60_left.bind (run row27029Orientation.signs 3 0xa17571b5b051))).map Grid.toRows)
def box27029_11_gram61_run0 : Option (Grid 12) := box27029_11_gram61_run0Rows.map Grid.ofRows
theorem box27029_11_gram61_run0_eq : (box27029_11_gram60_left.bind (run row27029Orientation.signs 3 0xa17571b5b051)) = box27029_11_gram61_run0 := by decide +kernel

theorem box27029_11_gram61_run : box27029_11_gram60_left.bind (run row27029Orientation.signs 3 0xa17571b5b051) = box27029_11_gram61_run0 :=
  box27029_11_gram61_run0_eq

def box27029_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram61_run0 0 0 3 11 (-50601354251828) false).map Grid.toRows)
def box27029_11_gram61_left : Option (Grid 12) := box27029_11_gram61_leftRows.map Grid.ofRows
theorem box27029_11_gram61_left_eq : splitChild? row27029Orientation.signs box27029_11_gram61_run0 0 0 3 11 (-50601354251828) false = box27029_11_gram61_left := by decide +kernel

def box27029_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram61_run0 0 0 3 11 (-50601354251828) true).map Grid.toRows)
def box27029_11_gram61_right : Option (Grid 12) := box27029_11_gram61_rightRows.map Grid.ofRows
theorem box27029_11_gram61_right_eq : splitChild? row27029Orientation.signs box27029_11_gram61_run0 0 0 3 11 (-50601354251828) true = box27029_11_gram61_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
