module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23069 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23069_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23069Pattern row23069Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box23069_10_start : Option (Grid 12) := box23069_10_startRows.map Grid.ofRows
theorem box23069_10_start_eq : (some (angleStart row23069Pattern row23069Cuts (208959985835573, 209329421742506))) = box23069_10_start := by decide +kernel

def box23069_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_10_start.bind (run row23069Orientation.signs 13 0x2130215332102153a9602130321095b7a064b273a2738273a073))).map Grid.toRows)
def box23069_10_gram0_run0 : Option (Grid 12) := box23069_10_gram0_run0Rows.map Grid.ofRows
theorem box23069_10_gram0_run0_eq : (box23069_10_start.bind (run row23069Orientation.signs 13 0x2130215332102153a9602130321095b7a064b273a2738273a073)) = box23069_10_gram0_run0 := by decide +kernel

theorem box23069_10_gram0_run : box23069_10_start.bind (run row23069Orientation.signs 13 0x2130215332102153a9602130321095b7a064b273a2738273a073) = box23069_10_gram0_run0 :=
  box23069_10_gram0_run0_eq

def box23069_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram0_run0 0 0 8 9 (115860414218537) false).map Grid.toRows)
def box23069_10_gram0_left : Option (Grid 12) := box23069_10_gram0_leftRows.map Grid.ofRows
theorem box23069_10_gram0_left_eq : splitChild? row23069Orientation.signs box23069_10_gram0_run0 0 0 8 9 (115860414218537) false = box23069_10_gram0_left := by decide +kernel

def box23069_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_10_gram0_run0 0 0 8 9 (115860414218537) true).map Grid.toRows)
def box23069_10_gram0_right : Option (Grid 12) := box23069_10_gram0_rightRows.map Grid.ofRows
theorem box23069_10_gram0_right_eq : splitChild? row23069Orientation.signs box23069_10_gram0_run0 0 0 8 9 (115860414218537) true = box23069_10_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
