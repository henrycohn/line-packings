module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27654 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27654_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27654Pattern row27654Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box27654_9_start : Option (Grid 12) := box27654_9_startRows.map Grid.ofRows
theorem box27654_9_start_eq : (some (angleStart row27654Pattern row27654Cuts (207112806300908, 207482242207841))) = box27654_9_start := by decide +kernel

def box27654_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_start.bind (run row27654Orientation.signs 5 0xa152a052853121509140))).map Grid.toRows)
def box27654_9_gram0_run0 : Option (Grid 12) := box27654_9_gram0_run0Rows.map Grid.ofRows
theorem box27654_9_gram0_run0_eq : (box27654_9_start.bind (run row27654Orientation.signs 5 0xa152a052853121509140)) = box27654_9_gram0_run0 := by decide +kernel

theorem box27654_9_gram0_run : box27654_9_start.bind (run row27654Orientation.signs 5 0xa152a052853121509140) = box27654_9_gram0_run0 :=
  box27654_9_gram0_run0_eq

def box27654_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram0_run0 0 0 0 7 (116428127277675) false).map Grid.toRows)
def box27654_9_gram0_left : Option (Grid 12) := box27654_9_gram0_leftRows.map Grid.ofRows
theorem box27654_9_gram0_left_eq : splitChild? row27654Orientation.signs box27654_9_gram0_run0 0 0 0 7 (116428127277675) false = box27654_9_gram0_left := by decide +kernel

def box27654_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram0_run0 0 0 0 7 (116428127277675) true).map Grid.toRows)
def box27654_9_gram0_right : Option (Grid 12) := box27654_9_gram0_rightRows.map Grid.ofRows
theorem box27654_9_gram0_right_eq : splitChild? row27654Orientation.signs box27654_9_gram0_run0 0 0 0 7 (116428127277675) true = box27654_9_gram0_right := by decide +kernel

def box27654_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram0_left.bind (run row27654Orientation.signs 1 0x8072))).map Grid.toRows)
def box27654_9_gram1_run0 : Option (Grid 12) := box27654_9_gram1_run0Rows.map Grid.ofRows
theorem box27654_9_gram1_run0_eq : (box27654_9_gram0_left.bind (run row27654Orientation.signs 1 0x8072)) = box27654_9_gram1_run0 := by decide +kernel

theorem box27654_9_gram1_run : box27654_9_gram0_left.bind (run row27654Orientation.signs 1 0x8072) = box27654_9_gram1_run0 :=
  box27654_9_gram1_run0_eq

def box27654_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram1_run0 0 0 1 7 (-99105104960547) false).map Grid.toRows)
def box27654_9_gram1_left : Option (Grid 12) := box27654_9_gram1_leftRows.map Grid.ofRows
theorem box27654_9_gram1_left_eq : splitChild? row27654Orientation.signs box27654_9_gram1_run0 0 0 1 7 (-99105104960547) false = box27654_9_gram1_left := by decide +kernel

def box27654_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram1_run0 0 0 1 7 (-99105104960547) true).map Grid.toRows)
def box27654_9_gram1_right : Option (Grid 12) := box27654_9_gram1_rightRows.map Grid.ofRows
theorem box27654_9_gram1_right_eq : splitChild? row27654Orientation.signs box27654_9_gram1_run0 0 0 1 7 (-99105104960547) true = box27654_9_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
