module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8434 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box8434_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8434Pattern row8434Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box8434_13_start : Option (Grid 12) := box8434_13_startRows.map Grid.ofRows
theorem box8434_13_start_eq : (some (angleStart row8434Pattern row8434Cuts (208590549928640, 208959985835573))) = box8434_13_start := by decide +kernel

def box8434_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_13_start.bind (run row8434Orientation.signs 17 0x213032102130321021303210403121307143437154b998a687a675b49874b3748174))).map Grid.toRows)
def box8434_13_gram0_run0 : Option (Grid 12) := box8434_13_gram0_run0Rows.map Grid.ofRows
theorem box8434_13_gram0_run0_eq : (box8434_13_start.bind (run row8434Orientation.signs 17 0x213032102130321021303210403121307143437154b998a687a675b49874b3748174)) = box8434_13_gram0_run0 := by decide +kernel

theorem box8434_13_gram0_run : box8434_13_start.bind (run row8434Orientation.signs 17 0x213032102130321021303210403121307143437154b998a687a675b49874b3748174) = box8434_13_gram0_run0 :=
  box8434_13_gram0_run0_eq

def box8434_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram0_run0 0 0 1 8 (144059943328807) false).map Grid.toRows)
def box8434_13_gram0_left : Option (Grid 12) := box8434_13_gram0_leftRows.map Grid.ofRows
theorem box8434_13_gram0_left_eq : splitChild? row8434Orientation.signs box8434_13_gram0_run0 0 0 1 8 (144059943328807) false = box8434_13_gram0_left := by decide +kernel

def box8434_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_13_gram0_run0 0 0 1 8 (144059943328807) true).map Grid.toRows)
def box8434_13_gram0_right : Option (Grid 12) := box8434_13_gram0_rightRows.map Grid.ofRows
theorem box8434_13_gram0_right_eq : splitChild? row8434Orientation.signs box8434_13_gram0_run0 0 0 1 8 (144059943328807) true = box8434_13_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
