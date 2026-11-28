module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30378 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30378_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30378Pattern row30378Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box30378_12_start : Option (Grid 12) := box30378_12_startRows.map Grid.ofRows
theorem box30378_12_start_eq : (some (angleStart row30378Pattern row30378Cuts (208221114021707, 208590549928640))) = box30378_12_start := by decide +kernel

def box30378_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_12_start.bind (run row30378Orientation.signs 16 0x97ba96ba75b9b7a9a9b7b7a9a9b796b7b7a9a9b7a697b7a9a9b7b796b2866082))).map Grid.toRows)
def box30378_12_gram0_run0 : Option (Grid 12) := box30378_12_gram0_run0Rows.map Grid.ofRows
theorem box30378_12_gram0_run0_eq : (box30378_12_start.bind (run row30378Orientation.signs 16 0x97ba96ba75b9b7a9a9b7b7a9a9b796b7b7a9a9b7a697b7a9a9b7b796b2866082)) = box30378_12_gram0_run0 := by decide +kernel

theorem box30378_12_gram0_run : box30378_12_start.bind (run row30378Orientation.signs 16 0x97ba96ba75b9b7a9a9b7b7a9a9b796b7b7a9a9b7a697b7a9a9b7b796b2866082) = box30378_12_gram0_run0 :=
  box30378_12_gram0_run0_eq

def box30378_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_12_gram0_run0 0 0 7 8 (126580222617790) false).map Grid.toRows)
def box30378_12_gram0_left : Option (Grid 12) := box30378_12_gram0_leftRows.map Grid.ofRows
theorem box30378_12_gram0_left_eq : splitChild? row30378Orientation.signs box30378_12_gram0_run0 0 0 7 8 (126580222617790) false = box30378_12_gram0_left := by decide +kernel

def box30378_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_12_gram0_run0 0 0 7 8 (126580222617790) true).map Grid.toRows)
def box30378_12_gram0_right : Option (Grid 12) := box30378_12_gram0_rightRows.map Grid.ofRows
theorem box30378_12_gram0_right_eq : splitChild? row30378Orientation.signs box30378_12_gram0_run0 0 0 7 8 (126580222617790) true = box30378_12_gram0_right := by decide +kernel

def box30378_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_12_gram0_right.bind (run row30378Orientation.signs 1 0x98b7))).map Grid.toRows)
def box30378_12_gram10_run0 : Option (Grid 12) := box30378_12_gram10_run0Rows.map Grid.ofRows
theorem box30378_12_gram10_run0_eq : (box30378_12_gram0_right.bind (run row30378Orientation.signs 1 0x98b7)) = box30378_12_gram10_run0 := by decide +kernel

theorem box30378_12_gram10_run : box30378_12_gram0_right.bind (run row30378Orientation.signs 1 0x98b7) = box30378_12_gram10_run0 :=
  box30378_12_gram10_run0_eq

def box30378_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_12_gram10_run0 0 0 7 8 (163152559539059) false).map Grid.toRows)
def box30378_12_gram10_left : Option (Grid 12) := box30378_12_gram10_leftRows.map Grid.ofRows
theorem box30378_12_gram10_left_eq : splitChild? row30378Orientation.signs box30378_12_gram10_run0 0 0 7 8 (163152559539059) false = box30378_12_gram10_left := by decide +kernel

def box30378_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_12_gram10_run0 0 0 7 8 (163152559539059) true).map Grid.toRows)
def box30378_12_gram10_right : Option (Grid 12) := box30378_12_gram10_rightRows.map Grid.ofRows
theorem box30378_12_gram10_right_eq : splitChild? row30378Orientation.signs box30378_12_gram10_run0 0 0 7 8 (163152559539059) true = box30378_12_gram10_right := by decide +kernel

def box30378_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_12_gram10_left.bind (run row30378Orientation.signs 23 0x63a7a69796baa69796baa697509396baa697908696ba96b798a7a697b497978396ba74ba98a7a697a38797837083))).map Grid.toRows)
def box30378_12_gram11_run0 : Option (Grid 12) := box30378_12_gram11_run0Rows.map Grid.ofRows
theorem box30378_12_gram11_run0_eq : (box30378_12_gram10_left.bind (run row30378Orientation.signs 23 0x63a7a69796baa69796baa697509396baa697908696ba96b798a7a697b497978396ba74ba98a7a697a38797837083)) = box30378_12_gram11_run0 := by decide +kernel

theorem box30378_12_gram11_run : box30378_12_gram10_left.bind (run row30378Orientation.signs 23 0x63a7a69796baa69796baa697509396baa697908696ba96b798a7a697b497978396ba74ba98a7a697a38797837083) = box30378_12_gram11_run0 :=
  box30378_12_gram11_run0_eq

def box30378_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_12_gram11_run0 0 0 7 11 (48262354558019) false).map Grid.toRows)
def box30378_12_gram11_left : Option (Grid 12) := box30378_12_gram11_leftRows.map Grid.ofRows
theorem box30378_12_gram11_left_eq : splitChild? row30378Orientation.signs box30378_12_gram11_run0 0 0 7 11 (48262354558019) false = box30378_12_gram11_left := by decide +kernel

def box30378_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_12_gram11_run0 0 0 7 11 (48262354558019) true).map Grid.toRows)
def box30378_12_gram11_right : Option (Grid 12) := box30378_12_gram11_rightRows.map Grid.ofRows
theorem box30378_12_gram11_right_eq : splitChild? row30378Orientation.signs box30378_12_gram11_run0 0 0 7 11 (48262354558019) true = box30378_12_gram11_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
