module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30378 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30378_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30378Pattern row30378Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box30378_8_start : Option (Grid 12) := box30378_8_startRows.map Grid.ofRows
theorem box30378_8_start_eq : (some (angleStart row30378Pattern row30378Cuts (206743370393976, 207112806300908))) = box30378_8_start := by decide +kernel

def box30378_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_8_start.bind (run row30378Orientation.signs 13 0x6130b7a9a9b796b721536380326075b9b7a9a9b7b796b2866082))).map Grid.toRows)
def box30378_8_gram0_run0 : Option (Grid 12) := box30378_8_gram0_run0Rows.map Grid.ofRows
theorem box30378_8_gram0_run0_eq : (box30378_8_start.bind (run row30378Orientation.signs 13 0x6130b7a9a9b796b721536380326075b9b7a9a9b7b796b2866082)) = box30378_8_gram0_run0 := by decide +kernel

theorem box30378_8_gram0_run : box30378_8_start.bind (run row30378Orientation.signs 13 0x6130b7a9a9b796b721536380326075b9b7a9a9b7b796b2866082) = box30378_8_gram0_run0 :=
  box30378_8_gram0_run0_eq

def box30378_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_8_gram0_run0 0 0 7 8 (124876516542077) false).map Grid.toRows)
def box30378_8_gram0_left : Option (Grid 12) := box30378_8_gram0_leftRows.map Grid.ofRows
theorem box30378_8_gram0_left_eq : splitChild? row30378Orientation.signs box30378_8_gram0_run0 0 0 7 8 (124876516542077) false = box30378_8_gram0_left := by decide +kernel

def box30378_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_8_gram0_run0 0 0 7 8 (124876516542077) true).map Grid.toRows)
def box30378_8_gram0_right : Option (Grid 12) := box30378_8_gram0_rightRows.map Grid.ofRows
theorem box30378_8_gram0_right_eq : splitChild? row30378Orientation.signs box30378_8_gram0_run0 0 0 7 8 (124876516542077) true = box30378_8_gram0_right := by decide +kernel

def box30378_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_8_gram0_right.bind (run row30378Orientation.signs 1 0x98b7))).map Grid.toRows)
def box30378_8_gram10_run0 : Option (Grid 12) := box30378_8_gram10_run0Rows.map Grid.ofRows
theorem box30378_8_gram10_run0_eq : (box30378_8_gram0_right.bind (run row30378Orientation.signs 1 0x98b7)) = box30378_8_gram10_run0 := by decide +kernel

theorem box30378_8_gram10_run : box30378_8_gram0_right.bind (run row30378Orientation.signs 1 0x98b7) = box30378_8_gram10_run0 :=
  box30378_8_gram10_run0_eq

def box30378_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_8_gram10_run0 0 0 7 8 (165994661421492) false).map Grid.toRows)
def box30378_8_gram10_left : Option (Grid 12) := box30378_8_gram10_leftRows.map Grid.ofRows
theorem box30378_8_gram10_left_eq : splitChild? row30378Orientation.signs box30378_8_gram10_run0 0 0 7 8 (165994661421492) false = box30378_8_gram10_left := by decide +kernel

def box30378_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_8_gram10_run0 0 0 7 8 (165994661421492) true).map Grid.toRows)
def box30378_8_gram10_right : Option (Grid 12) := box30378_8_gram10_rightRows.map Grid.ofRows
theorem box30378_8_gram10_right_eq : splitChild? row30378Orientation.signs box30378_8_gram10_run0 0 0 7 8 (165994661421492) true = box30378_8_gram10_right := by decide +kernel

def box30378_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_8_gram10_left.bind (run row30378Orientation.signs 9 0x96baa697908696ba96b798a7a38797837083))).map Grid.toRows)
def box30378_8_gram11_run0 : Option (Grid 12) := box30378_8_gram11_run0Rows.map Grid.ofRows
theorem box30378_8_gram11_run0_eq : (box30378_8_gram10_left.bind (run row30378Orientation.signs 9 0x96baa697908696ba96b798a7a38797837083)) = box30378_8_gram11_run0 := by decide +kernel

theorem box30378_8_gram11_run : box30378_8_gram10_left.bind (run row30378Orientation.signs 9 0x96baa697908696ba96b798a7a38797837083) = box30378_8_gram11_run0 :=
  box30378_8_gram11_run0_eq

def box30378_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_8_gram11_run0 0 0 7 11 (55743935443884) false).map Grid.toRows)
def box30378_8_gram11_left : Option (Grid 12) := box30378_8_gram11_leftRows.map Grid.ofRows
theorem box30378_8_gram11_left_eq : splitChild? row30378Orientation.signs box30378_8_gram11_run0 0 0 7 11 (55743935443884) false = box30378_8_gram11_left := by decide +kernel

def box30378_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_8_gram11_run0 0 0 7 11 (55743935443884) true).map Grid.toRows)
def box30378_8_gram11_right : Option (Grid 12) := box30378_8_gram11_rightRows.map Grid.ofRows
theorem box30378_8_gram11_right_eq : splitChild? row30378Orientation.signs box30378_8_gram11_run0 0 0 7 11 (55743935443884) true = box30378_8_gram11_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
