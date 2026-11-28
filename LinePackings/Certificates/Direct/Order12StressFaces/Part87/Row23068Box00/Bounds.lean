module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23068 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23068_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23068Pattern row23068Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
def box23068_0_start : Option (Grid 12) := box23068_0_startRows.map Grid.ofRows
theorem box23068_0_start_eq : (some (angleStart row23068Pattern row23068Cuts (203787883138514, 204157319045446))) = box23068_0_start := by decide +kernel

def box23068_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_0_start.bind (run row23068Orientation.signs 16 0x21532130712032107094215374602130321021537032b4816490439021303210))).map Grid.toRows)
def box23068_0_gram0_run0 : Option (Grid 12) := box23068_0_gram0_run0Rows.map Grid.ofRows
theorem box23068_0_gram0_run0_eq : (box23068_0_start.bind (run row23068Orientation.signs 16 0x21532130712032107094215374602130321021537032b4816490439021303210)) = box23068_0_gram0_run0 := by decide +kernel

theorem box23068_0_gram0_run : box23068_0_start.bind (run row23068Orientation.signs 16 0x21532130712032107094215374602130321021537032b4816490439021303210) = box23068_0_gram0_run0 :=
  box23068_0_gram0_run0_eq

def box23068_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_0_gram0_run0 0 0 1 11 (78100613879740) false).map Grid.toRows)
def box23068_0_gram0_left : Option (Grid 12) := box23068_0_gram0_leftRows.map Grid.ofRows
theorem box23068_0_gram0_left_eq : splitChild? row23068Orientation.signs box23068_0_gram0_run0 0 0 1 11 (78100613879740) false = box23068_0_gram0_left := by decide +kernel

def box23068_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_0_gram0_run0 0 0 1 11 (78100613879740) true).map Grid.toRows)
def box23068_0_gram0_right : Option (Grid 12) := box23068_0_gram0_rightRows.map Grid.ofRows
theorem box23068_0_gram0_right_eq : splitChild? row23068Orientation.signs box23068_0_gram0_run0 0 0 1 11 (78100613879740) true = box23068_0_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
