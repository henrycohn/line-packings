module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30378 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30378_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30378Pattern row30378Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box30378_11_start : Option (Grid 12) := box30378_11_startRows.map Grid.ofRows
theorem box30378_11_start_eq : (some (angleStart row30378Pattern row30378Cuts (207851678114774, 208221114021707))) = box30378_11_start := by decide +kernel

def box30378_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_11_start.bind (run row30378Orientation.signs 11 0x96b796bab7a9a9b7a69796ba75b9b7a9a9b7b2866082))).map Grid.toRows)
def box30378_11_gram0_run0 : Option (Grid 12) := box30378_11_gram0_run0Rows.map Grid.ofRows
theorem box30378_11_gram0_run0_eq : (box30378_11_start.bind (run row30378Orientation.signs 11 0x96b796bab7a9a9b7a69796ba75b9b7a9a9b7b2866082)) = box30378_11_gram0_run0 := by decide +kernel

theorem box30378_11_gram0_run : box30378_11_start.bind (run row30378Orientation.signs 11 0x96b796bab7a9a9b7a69796ba75b9b7a9a9b7b2866082) = box30378_11_gram0_run0 :=
  box30378_11_gram0_run0_eq

def box30378_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_11_gram0_run0 0 0 7 8 (127494393423496) false).map Grid.toRows)
def box30378_11_gram0_left : Option (Grid 12) := box30378_11_gram0_leftRows.map Grid.ofRows
theorem box30378_11_gram0_left_eq : splitChild? row30378Orientation.signs box30378_11_gram0_run0 0 0 7 8 (127494393423496) false = box30378_11_gram0_left := by decide +kernel

def box30378_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_11_gram0_run0 0 0 7 8 (127494393423496) true).map Grid.toRows)
def box30378_11_gram0_right : Option (Grid 12) := box30378_11_gram0_rightRows.map Grid.ofRows
theorem box30378_11_gram0_right_eq : splitChild? row30378Orientation.signs box30378_11_gram0_run0 0 0 7 8 (127494393423496) true = box30378_11_gram0_right := by decide +kernel

def box30378_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_11_gram0_right.bind (run row30378Orientation.signs 1 0x98b7))).map Grid.toRows)
def box30378_11_gram10_run0 : Option (Grid 12) := box30378_11_gram10_run0Rows.map Grid.ofRows
theorem box30378_11_gram10_run0_eq : (box30378_11_gram0_right.bind (run row30378Orientation.signs 1 0x98b7)) = box30378_11_gram10_run0 := by decide +kernel

theorem box30378_11_gram10_run : box30378_11_gram0_right.bind (run row30378Orientation.signs 1 0x98b7) = box30378_11_gram10_run0 :=
  box30378_11_gram10_run0_eq

def box30378_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_11_gram10_run0 0 0 7 8 (166051735042843) false).map Grid.toRows)
def box30378_11_gram10_left : Option (Grid 12) := box30378_11_gram10_leftRows.map Grid.ofRows
theorem box30378_11_gram10_left_eq : splitChild? row30378Orientation.signs box30378_11_gram10_run0 0 0 7 8 (166051735042843) false = box30378_11_gram10_left := by decide +kernel

def box30378_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_11_gram10_run0 0 0 7 8 (166051735042843) true).map Grid.toRows)
def box30378_11_gram10_right : Option (Grid 12) := box30378_11_gram10_rightRows.map Grid.ofRows
theorem box30378_11_gram10_right_eq : splitChild? row30378Orientation.signs box30378_11_gram10_run0 0 0 7 8 (166051735042843) true = box30378_11_gram10_right := by decide +kernel

def box30378_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_11_gram10_left.bind (run row30378Orientation.signs 5 0x908696b798a7a3879783))).map Grid.toRows)
def box30378_11_gram11_run0 : Option (Grid 12) := box30378_11_gram11_run0Rows.map Grid.ofRows
theorem box30378_11_gram11_run0_eq : (box30378_11_gram10_left.bind (run row30378Orientation.signs 5 0x908696b798a7a3879783)) = box30378_11_gram11_run0 := by decide +kernel

theorem box30378_11_gram11_run : box30378_11_gram10_left.bind (run row30378Orientation.signs 5 0x908696b798a7a3879783) = box30378_11_gram11_run0 :=
  box30378_11_gram11_run0_eq

def box30378_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_11_gram11_run0 0 0 7 11 (50049143073933) false).map Grid.toRows)
def box30378_11_gram11_left : Option (Grid 12) := box30378_11_gram11_leftRows.map Grid.ofRows
theorem box30378_11_gram11_left_eq : splitChild? row30378Orientation.signs box30378_11_gram11_run0 0 0 7 11 (50049143073933) false = box30378_11_gram11_left := by decide +kernel

def box30378_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_11_gram11_run0 0 0 7 11 (50049143073933) true).map Grid.toRows)
def box30378_11_gram11_right : Option (Grid 12) := box30378_11_gram11_rightRows.map Grid.ofRows
theorem box30378_11_gram11_right_eq : splitChild? row30378Orientation.signs box30378_11_gram11_run0 0 0 7 11 (50049143073933) true = box30378_11_gram11_right := by decide +kernel

def box30378_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_11_gram11_left.bind (run row30378Orientation.signs 1 0x96b7))).map Grid.toRows)
def box30378_11_gram12_run0 : Option (Grid 12) := box30378_11_gram12_run0Rows.map Grid.ofRows
theorem box30378_11_gram12_run0_eq : (box30378_11_gram11_left.bind (run row30378Orientation.signs 1 0x96b7)) = box30378_11_gram12_run0 := by decide +kernel

theorem box30378_11_gram12_run : box30378_11_gram11_left.bind (run row30378Orientation.signs 1 0x96b7) = box30378_11_gram12_run0 :=
  box30378_11_gram12_run0_eq

def box30378_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_11_gram12_run0 0 0 7 8 (146773064233169) false).map Grid.toRows)
def box30378_11_gram12_left : Option (Grid 12) := box30378_11_gram12_leftRows.map Grid.ofRows
theorem box30378_11_gram12_left_eq : splitChild? row30378Orientation.signs box30378_11_gram12_run0 0 0 7 8 (146773064233169) false = box30378_11_gram12_left := by decide +kernel

def box30378_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_11_gram12_run0 0 0 7 8 (146773064233169) true).map Grid.toRows)
def box30378_11_gram12_right : Option (Grid 12) := box30378_11_gram12_rightRows.map Grid.ofRows
theorem box30378_11_gram12_right_eq : splitChild? row30378Orientation.signs box30378_11_gram12_run0 0 0 7 8 (146773064233169) true = box30378_11_gram12_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
