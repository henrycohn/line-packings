module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17156 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17156_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17156Pattern row17156Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box17156_9_start : Option (Grid 12) := box17156_9_startRows.map Grid.ofRows
theorem box17156_9_start_eq : (some (angleStart row17156Pattern row17156Cuts (207112806300908, 207482242207841))) = box17156_9_start := by decide +kernel

def box17156_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_start.bind (run row17156Orientation.signs 2 0x73525142))).map Grid.toRows)
def box17156_9_gram0_run0 : Option (Grid 12) := box17156_9_gram0_run0Rows.map Grid.ofRows
theorem box17156_9_gram0_run0_eq : (box17156_9_start.bind (run row17156Orientation.signs 2 0x73525142)) = box17156_9_gram0_run0 := by decide +kernel

theorem box17156_9_gram0_run : box17156_9_start.bind (run row17156Orientation.signs 2 0x73525142) = box17156_9_gram0_run0 :=
  box17156_9_gram0_run0_eq

def box17156_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram0_run0 0 0 1 6 (-117528569079969) false).map Grid.toRows)
def box17156_9_gram0_left : Option (Grid 12) := box17156_9_gram0_leftRows.map Grid.ofRows
theorem box17156_9_gram0_left_eq : splitChild? row17156Orientation.signs box17156_9_gram0_run0 0 0 1 6 (-117528569079969) false = box17156_9_gram0_left := by decide +kernel

def box17156_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram0_run0 0 0 1 6 (-117528569079969) true).map Grid.toRows)
def box17156_9_gram0_right : Option (Grid 12) := box17156_9_gram0_rightRows.map Grid.ofRows
theorem box17156_9_gram0_right_eq : splitChild? row17156Orientation.signs box17156_9_gram0_run0 0 0 1 6 (-117528569079969) true = box17156_9_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
