module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29713 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box29713_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29713Pattern row29713Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box29713_12_start : Option (Grid 12) := box29713_12_startRows.map Grid.ofRows
theorem box29713_12_start_eq : (some (angleStart row29713Pattern row29713Cuts (208221114021707, 208590549928640))) = box29713_12_start := by decide +kernel

def box29713_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_start.bind (run row29713Orientation.signs 5 0xb0a7a8645263b891a470))).map Grid.toRows)
def box29713_12_gram0_run0 : Option (Grid 12) := box29713_12_gram0_run0Rows.map Grid.ofRows
theorem box29713_12_gram0_run0_eq : (box29713_12_start.bind (run row29713Orientation.signs 5 0xb0a7a8645263b891a470)) = box29713_12_gram0_run0 := by decide +kernel

theorem box29713_12_gram0_run : box29713_12_start.bind (run row29713Orientation.signs 5 0xb0a7a8645263b891a470) = box29713_12_gram0_run0 :=
  box29713_12_gram0_run0_eq

def box29713_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram0_run0 0 0 1 10 (115751212583107) false).map Grid.toRows)
def box29713_12_gram0_left : Option (Grid 12) := box29713_12_gram0_leftRows.map Grid.ofRows
theorem box29713_12_gram0_left_eq : splitChild? row29713Orientation.signs box29713_12_gram0_run0 0 0 1 10 (115751212583107) false = box29713_12_gram0_left := by decide +kernel

def box29713_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram0_run0 0 0 1 10 (115751212583107) true).map Grid.toRows)
def box29713_12_gram0_right : Option (Grid 12) := box29713_12_gram0_rightRows.map Grid.ofRows
theorem box29713_12_gram0_right_eq : splitChild? row29713Orientation.signs box29713_12_gram0_run0 0 0 1 10 (115751212583107) true = box29713_12_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
