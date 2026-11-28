module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27719 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27719_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27719Pattern row27719Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
def box27719_4_start : Option (Grid 12) := box27719_4_startRows.map Grid.ofRows
theorem box27719_4_start_eq : (some (angleStart row27719Pattern row27719Cuts (205265626766245, 205635062673177))) = box27719_4_start := by decide +kernel

def box27719_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_start.bind (run row27719Orientation.signs 13 0x21303210213032102130321021303210213052b663a5a953b041))).map Grid.toRows)
def box27719_4_gram0_run0 : Option (Grid 12) := box27719_4_gram0_run0Rows.map Grid.ofRows
theorem box27719_4_gram0_run0_eq : (box27719_4_start.bind (run row27719Orientation.signs 13 0x21303210213032102130321021303210213052b663a5a953b041)) = box27719_4_gram0_run0 := by decide +kernel

theorem box27719_4_gram0_run : box27719_4_start.bind (run row27719Orientation.signs 13 0x21303210213032102130321021303210213052b663a5a953b041) = box27719_4_gram0_run0 :=
  box27719_4_gram0_run0_eq

def box27719_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram0_run0 0 0 0 6 (111770001300543) false).map Grid.toRows)
def box27719_4_gram0_left : Option (Grid 12) := box27719_4_gram0_leftRows.map Grid.ofRows
theorem box27719_4_gram0_left_eq : splitChild? row27719Orientation.signs box27719_4_gram0_run0 0 0 0 6 (111770001300543) false = box27719_4_gram0_left := by decide +kernel

def box27719_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram0_run0 0 0 0 6 (111770001300543) true).map Grid.toRows)
def box27719_4_gram0_right : Option (Grid 12) := box27719_4_gram0_rightRows.map Grid.ofRows
theorem box27719_4_gram0_right_eq : splitChild? row27719Orientation.signs box27719_4_gram0_run0 0 0 0 6 (111770001300543) true = box27719_4_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
