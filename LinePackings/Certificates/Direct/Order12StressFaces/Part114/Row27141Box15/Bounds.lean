module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27141 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27141_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27141Pattern row27141Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box27141_15_start : Option (Grid 12) := box27141_15_startRows.map Grid.ofRows
theorem box27141_15_start_eq : (some (angleStart row27141Pattern row27141Cuts (209329421742506, 209698857649439))) = box27141_15_start := by decide +kernel

def box27141_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_start.bind (run row27141Orientation.signs 9 0x321074a692a663a454a3a04398b1b0419041))).map Grid.toRows)
def box27141_15_gram0_run0 : Option (Grid 12) := box27141_15_gram0_run0Rows.map Grid.ofRows
theorem box27141_15_gram0_run0_eq : (box27141_15_start.bind (run row27141Orientation.signs 9 0x321074a692a663a454a3a04398b1b0419041)) = box27141_15_gram0_run0 := by decide +kernel

theorem box27141_15_gram0_run : box27141_15_start.bind (run row27141Orientation.signs 9 0x321074a692a663a454a3a04398b1b0419041) = box27141_15_gram0_run0 :=
  box27141_15_gram0_run0_eq

def box27141_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram0_run0 0 0 1 6 (121726370613165) false).map Grid.toRows)
def box27141_15_gram0_left : Option (Grid 12) := box27141_15_gram0_leftRows.map Grid.ofRows
theorem box27141_15_gram0_left_eq : splitChild? row27141Orientation.signs box27141_15_gram0_run0 0 0 1 6 (121726370613165) false = box27141_15_gram0_left := by decide +kernel

def box27141_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram0_run0 0 0 1 6 (121726370613165) true).map Grid.toRows)
def box27141_15_gram0_right : Option (Grid 12) := box27141_15_gram0_rightRows.map Grid.ofRows
theorem box27141_15_gram0_right_eq : splitChild? row27141Orientation.signs box27141_15_gram0_run0 0 0 1 6 (121726370613165) true = box27141_15_gram0_right := by decide +kernel

def box27141_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram0_left.bind (run row27141Orientation.signs 1 0xa165))).map Grid.toRows)
def box27141_15_gram1_run0 : Option (Grid 12) := box27141_15_gram1_run0Rows.map Grid.ofRows
theorem box27141_15_gram1_run0_eq : (box27141_15_gram0_left.bind (run row27141Orientation.signs 1 0xa165)) = box27141_15_gram1_run0 := by decide +kernel

theorem box27141_15_gram1_run : box27141_15_gram0_left.bind (run row27141Orientation.signs 1 0xa165) = box27141_15_gram1_run0 :=
  box27141_15_gram1_run0_eq

def box27141_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram1_run0 0 0 4 6 (-82336894351803) false).map Grid.toRows)
def box27141_15_gram1_left : Option (Grid 12) := box27141_15_gram1_leftRows.map Grid.ofRows
theorem box27141_15_gram1_left_eq : splitChild? row27141Orientation.signs box27141_15_gram1_run0 0 0 4 6 (-82336894351803) false = box27141_15_gram1_left := by decide +kernel

def box27141_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram1_run0 0 0 4 6 (-82336894351803) true).map Grid.toRows)
def box27141_15_gram1_right : Option (Grid 12) := box27141_15_gram1_rightRows.map Grid.ofRows
theorem box27141_15_gram1_right_eq : splitChild? row27141Orientation.signs box27141_15_gram1_run0 0 0 4 6 (-82336894351803) true = box27141_15_gram1_right := by decide +kernel

def box27141_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram0_right.bind (run row27141Orientation.signs 1 0xb691))).map Grid.toRows)
def box27141_15_gram36_run0 : Option (Grid 12) := box27141_15_gram36_run0Rows.map Grid.ofRows
theorem box27141_15_gram36_run0_eq : (box27141_15_gram0_right.bind (run row27141Orientation.signs 1 0xb691)) = box27141_15_gram36_run0 := by decide +kernel

theorem box27141_15_gram36_run : box27141_15_gram0_right.bind (run row27141Orientation.signs 1 0xb691) = box27141_15_gram36_run0 :=
  box27141_15_gram36_run0_eq

def box27141_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram36_run0 0 0 4 6 (-82336894351803) false).map Grid.toRows)
def box27141_15_gram36_left : Option (Grid 12) := box27141_15_gram36_leftRows.map Grid.ofRows
theorem box27141_15_gram36_left_eq : splitChild? row27141Orientation.signs box27141_15_gram36_run0 0 0 4 6 (-82336894351803) false = box27141_15_gram36_left := by decide +kernel

def box27141_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram36_run0 0 0 4 6 (-82336894351803) true).map Grid.toRows)
def box27141_15_gram36_right : Option (Grid 12) := box27141_15_gram36_rightRows.map Grid.ofRows
theorem box27141_15_gram36_right_eq : splitChild? row27141Orientation.signs box27141_15_gram36_run0 0 0 4 6 (-82336894351803) true = box27141_15_gram36_right := by decide +kernel

theorem box27141_15_gram38_run : box27141_15_gram36_right.bind (run row27141Orientation.signs 0 0x0) = box27141_15_gram36_right :=
  run_from_zero row27141Orientation.signs 0 box27141_15_gram36_right

def box27141_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram36_right 0 0 1 6 (165712614131302) false).map Grid.toRows)
def box27141_15_gram38_left : Option (Grid 12) := box27141_15_gram38_leftRows.map Grid.ofRows
theorem box27141_15_gram38_left_eq : splitChild? row27141Orientation.signs box27141_15_gram36_right 0 0 1 6 (165712614131302) false = box27141_15_gram38_left := by decide +kernel

def box27141_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram36_right 0 0 1 6 (165712614131302) true).map Grid.toRows)
def box27141_15_gram38_right : Option (Grid 12) := box27141_15_gram38_rightRows.map Grid.ofRows
theorem box27141_15_gram38_right_eq : splitChild? row27141Orientation.signs box27141_15_gram36_right 0 0 1 6 (165712614131302) true = box27141_15_gram38_right := by decide +kernel

def box27141_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram38_left.bind (run row27141Orientation.signs 3 0x86b998b1b165))).map Grid.toRows)
def box27141_15_gram39_run0 : Option (Grid 12) := box27141_15_gram39_run0Rows.map Grid.ofRows
theorem box27141_15_gram39_run0_eq : (box27141_15_gram38_left.bind (run row27141Orientation.signs 3 0x86b998b1b165)) = box27141_15_gram39_run0 := by decide +kernel

theorem box27141_15_gram39_run : box27141_15_gram38_left.bind (run row27141Orientation.signs 3 0x86b998b1b165) = box27141_15_gram39_run0 :=
  box27141_15_gram39_run0_eq

def box27141_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram39_run0 0 0 4 6 (-56106633152703) false).map Grid.toRows)
def box27141_15_gram39_left : Option (Grid 12) := box27141_15_gram39_leftRows.map Grid.ofRows
theorem box27141_15_gram39_left_eq : splitChild? row27141Orientation.signs box27141_15_gram39_run0 0 0 4 6 (-56106633152703) false = box27141_15_gram39_left := by decide +kernel

def box27141_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram39_run0 0 0 4 6 (-56106633152703) true).map Grid.toRows)
def box27141_15_gram39_right : Option (Grid 12) := box27141_15_gram39_rightRows.map Grid.ofRows
theorem box27141_15_gram39_right_eq : splitChild? row27141Orientation.signs box27141_15_gram39_run0 0 0 4 6 (-56106633152703) true = box27141_15_gram39_right := by decide +kernel

def box27141_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram39_left.bind (run row27141Orientation.signs 6 0x74a642a693a463a4a9646041))).map Grid.toRows)
def box27141_15_gram40_run0 : Option (Grid 12) := box27141_15_gram40_run0Rows.map Grid.ofRows
theorem box27141_15_gram40_run0_eq : (box27141_15_gram39_left.bind (run row27141Orientation.signs 6 0x74a642a693a463a4a9646041)) = box27141_15_gram40_run0 := by decide +kernel

theorem box27141_15_gram40_run : box27141_15_gram39_left.bind (run row27141Orientation.signs 6 0x74a642a693a463a4a9646041) = box27141_15_gram40_run0 :=
  box27141_15_gram40_run0_eq

def box27141_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram40_run0 0 0 1 6 (143719492372233) false).map Grid.toRows)
def box27141_15_gram40_left : Option (Grid 12) := box27141_15_gram40_leftRows.map Grid.ofRows
theorem box27141_15_gram40_left_eq : splitChild? row27141Orientation.signs box27141_15_gram40_run0 0 0 1 6 (143719492372233) false = box27141_15_gram40_left := by decide +kernel

def box27141_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram40_run0 0 0 1 6 (143719492372233) true).map Grid.toRows)
def box27141_15_gram40_right : Option (Grid 12) := box27141_15_gram40_rightRows.map Grid.ofRows
theorem box27141_15_gram40_right_eq : splitChild? row27141Orientation.signs box27141_15_gram40_run0 0 0 1 6 (143719492372233) true = box27141_15_gram40_right := by decide +kernel

theorem box27141_15_gram41_run : box27141_15_gram40_left.bind (run row27141Orientation.signs 0 0x0) = box27141_15_gram40_left :=
  run_from_zero row27141Orientation.signs 0 box27141_15_gram40_left

def box27141_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram40_left 0 0 4 6 (-69221763752253) false).map Grid.toRows)
def box27141_15_gram41_left : Option (Grid 12) := box27141_15_gram41_leftRows.map Grid.ofRows
theorem box27141_15_gram41_left_eq : splitChild? row27141Orientation.signs box27141_15_gram40_left 0 0 4 6 (-69221763752253) false = box27141_15_gram41_left := by decide +kernel

def box27141_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram40_left 0 0 4 6 (-69221763752253) true).map Grid.toRows)
def box27141_15_gram41_right : Option (Grid 12) := box27141_15_gram41_rightRows.map Grid.ofRows
theorem box27141_15_gram41_right_eq : splitChild? row27141Orientation.signs box27141_15_gram40_left 0 0 4 6 (-69221763752253) true = box27141_15_gram41_right := by decide +kernel

def box27141_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram41_right.bind (run row27141Orientation.signs 3 0x849393a4a964))).map Grid.toRows)
def box27141_15_gram53_run0 : Option (Grid 12) := box27141_15_gram53_run0Rows.map Grid.ofRows
theorem box27141_15_gram53_run0_eq : (box27141_15_gram41_right.bind (run row27141Orientation.signs 3 0x849393a4a964)) = box27141_15_gram53_run0 := by decide +kernel

theorem box27141_15_gram53_run : box27141_15_gram41_right.bind (run row27141Orientation.signs 3 0x849393a4a964) = box27141_15_gram53_run0 :=
  box27141_15_gram53_run0_eq

def box27141_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram53_run0 0 0 1 6 (132722931492699) false).map Grid.toRows)
def box27141_15_gram53_left : Option (Grid 12) := box27141_15_gram53_leftRows.map Grid.ofRows
theorem box27141_15_gram53_left_eq : splitChild? row27141Orientation.signs box27141_15_gram53_run0 0 0 1 6 (132722931492699) false = box27141_15_gram53_left := by decide +kernel

def box27141_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram53_run0 0 0 1 6 (132722931492699) true).map Grid.toRows)
def box27141_15_gram53_right : Option (Grid 12) := box27141_15_gram53_rightRows.map Grid.ofRows
theorem box27141_15_gram53_right_eq : splitChild? row27141Orientation.signs box27141_15_gram53_run0 0 0 1 6 (132722931492699) true = box27141_15_gram53_right := by decide +kernel

def box27141_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram39_right.bind (run row27141Orientation.signs 2 0xa041a164))).map Grid.toRows)
def box27141_15_gram71_run0 : Option (Grid 12) := box27141_15_gram71_run0Rows.map Grid.ofRows
theorem box27141_15_gram71_run0_eq : (box27141_15_gram39_right.bind (run row27141Orientation.signs 2 0xa041a164)) = box27141_15_gram71_run0 := by decide +kernel

theorem box27141_15_gram71_run : box27141_15_gram39_right.bind (run row27141Orientation.signs 2 0xa041a164) = box27141_15_gram71_run0 :=
  box27141_15_gram71_run0_eq

def box27141_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram71_run0 0 0 1 6 (143719492372233) false).map Grid.toRows)
def box27141_15_gram71_left : Option (Grid 12) := box27141_15_gram71_leftRows.map Grid.ofRows
theorem box27141_15_gram71_left_eq : splitChild? row27141Orientation.signs box27141_15_gram71_run0 0 0 1 6 (143719492372233) false = box27141_15_gram71_left := by decide +kernel

def box27141_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram71_run0 0 0 1 6 (143719492372233) true).map Grid.toRows)
def box27141_15_gram71_right : Option (Grid 12) := box27141_15_gram71_rightRows.map Grid.ofRows
theorem box27141_15_gram71_right_eq : splitChild? row27141Orientation.signs box27141_15_gram71_run0 0 0 1 6 (143719492372233) true = box27141_15_gram71_right := by decide +kernel

def box27141_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram71_right.bind (run row27141Orientation.signs 4 0x76a2b165b6916041))).map Grid.toRows)
def box27141_15_gram85_run0 : Option (Grid 12) := box27141_15_gram85_run0Rows.map Grid.ofRows
theorem box27141_15_gram85_run0_eq : (box27141_15_gram71_right.bind (run row27141Orientation.signs 4 0x76a2b165b6916041)) = box27141_15_gram85_run0 := by decide +kernel

theorem box27141_15_gram85_run : box27141_15_gram71_right.bind (run row27141Orientation.signs 4 0x76a2b165b6916041) = box27141_15_gram85_run0 :=
  box27141_15_gram85_run0_eq

def box27141_15_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram85_run0 0 0 4 6 (-42991502553153) false).map Grid.toRows)
def box27141_15_gram85_left : Option (Grid 12) := box27141_15_gram85_leftRows.map Grid.ofRows
theorem box27141_15_gram85_left_eq : splitChild? row27141Orientation.signs box27141_15_gram85_run0 0 0 4 6 (-42991502553153) false = box27141_15_gram85_left := by decide +kernel

def box27141_15_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram85_run0 0 0 4 6 (-42991502553153) true).map Grid.toRows)
def box27141_15_gram85_right : Option (Grid 12) := box27141_15_gram85_rightRows.map Grid.ofRows
theorem box27141_15_gram85_right_eq : splitChild? row27141Orientation.signs box27141_15_gram85_run0 0 0 4 6 (-42991502553153) true = box27141_15_gram85_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
