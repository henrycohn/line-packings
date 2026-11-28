module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11394 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11394_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11394Pattern row11394Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box11394_8_start : Option (Grid 12) := box11394_8_startRows.map Grid.ofRows
theorem box11394_8_start_eq : (some (angleStart row11394Pattern row11394Cuts (206743370393976, 207112806300908))) = box11394_8_start := by decide +kernel

def box11394_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_start.bind (run row11394Orientation.signs 27 0xb4a9a5714031b580a4b9b4a9b084b1838143a172438140312130a4b9b4a9a2b6b2768143b07243813270a4b9b4a9a384a184b372a372))).map Grid.toRows)
def box11394_8_gram0_run0 : Option (Grid 12) := box11394_8_gram0_run0Rows.map Grid.ofRows
theorem box11394_8_gram0_run0_eq : (box11394_8_start.bind (run row11394Orientation.signs 27 0xb4a9a5714031b580a4b9b4a9b084b1838143a172438140312130a4b9b4a9a2b6b2768143b07243813270a4b9b4a9a384a184b372a372)) = box11394_8_gram0_run0 := by decide +kernel

theorem box11394_8_gram0_run : box11394_8_start.bind (run row11394Orientation.signs 27 0xb4a9a5714031b580a4b9b4a9b084b1838143a172438140312130a4b9b4a9a2b6b2768143b07243813270a4b9b4a9a384a184b372a372) = box11394_8_gram0_run0 :=
  box11394_8_gram0_run0_eq

def box11394_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram0_run0 0 0 5 11 (-98271832515500) false).map Grid.toRows)
def box11394_8_gram0_left : Option (Grid 12) := box11394_8_gram0_leftRows.map Grid.ofRows
theorem box11394_8_gram0_left_eq : splitChild? row11394Orientation.signs box11394_8_gram0_run0 0 0 5 11 (-98271832515500) false = box11394_8_gram0_left := by decide +kernel

def box11394_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram0_run0 0 0 5 11 (-98271832515500) true).map Grid.toRows)
def box11394_8_gram0_right : Option (Grid 12) := box11394_8_gram0_rightRows.map Grid.ofRows
theorem box11394_8_gram0_right_eq : splitChild? row11394Orientation.signs box11394_8_gram0_run0 0 0 5 11 (-98271832515500) true = box11394_8_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
