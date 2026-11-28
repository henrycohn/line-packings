module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (203972601091980, 204157319045446)))).map Grid.toRows)
def box12112_1_start : Option (Grid 12) := box12112_1_startRows.map Grid.ofRows
theorem box12112_1_start_eq : (some (angleStart row12112Pattern row12112Cuts (203972601091980, 204157319045446))) = box12112_1_start := by decide +kernel

def box12112_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_start.bind (run row12112Orientation.signs 3 0x3210b3874031))).map Grid.toRows)
def box12112_1_gram0_run0 : Option (Grid 12) := box12112_1_gram0_run0Rows.map Grid.ofRows
theorem box12112_1_gram0_run0_eq : (box12112_1_start.bind (run row12112Orientation.signs 3 0x3210b3874031)) = box12112_1_gram0_run0 := by decide +kernel

theorem box12112_1_gram0_run : box12112_1_start.bind (run row12112Orientation.signs 3 0x3210b3874031) = box12112_1_gram0_run0 :=
  box12112_1_gram0_run0_eq

def box12112_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram0_run0 0 0 3 6 (9860981572617) false).map Grid.toRows)
def box12112_1_gram0_left : Option (Grid 12) := box12112_1_gram0_leftRows.map Grid.ofRows
theorem box12112_1_gram0_left_eq : splitChild? row12112Orientation.signs box12112_1_gram0_run0 0 0 3 6 (9860981572617) false = box12112_1_gram0_left := by decide +kernel

def box12112_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram0_run0 0 0 3 6 (9860981572617) true).map Grid.toRows)
def box12112_1_gram0_right : Option (Grid 12) := box12112_1_gram0_rightRows.map Grid.ofRows
theorem box12112_1_gram0_right_eq : splitChild? row12112Orientation.signs box12112_1_gram0_run0 0 0 3 6 (9860981572617) true = box12112_1_gram0_right := by decide +kernel

theorem box12112_1_gram1_run : box12112_1_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_1_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_1_gram0_left

def box12112_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram0_left 0 0 3 6 (-87287187163798) false).map Grid.toRows)
def box12112_1_gram1_left : Option (Grid 12) := box12112_1_gram1_leftRows.map Grid.ofRows
theorem box12112_1_gram1_left_eq : splitChild? row12112Orientation.signs box12112_1_gram0_left 0 0 3 6 (-87287187163798) false = box12112_1_gram1_left := by decide +kernel

def box12112_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram0_left 0 0 3 6 (-87287187163798) true).map Grid.toRows)
def box12112_1_gram1_right : Option (Grid 12) := box12112_1_gram1_rightRows.map Grid.ofRows
theorem box12112_1_gram1_right_eq : splitChild? row12112Orientation.signs box12112_1_gram0_left 0 0 3 6 (-87287187163798) true = box12112_1_gram1_right := by decide +kernel

theorem box12112_1_gram55_run : box12112_1_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_1_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_1_gram1_right

def box12112_1_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram1_right 0 0 2 8 (-109151191377454) false).map Grid.toRows)
def box12112_1_gram55_left : Option (Grid 12) := box12112_1_gram55_leftRows.map Grid.ofRows
theorem box12112_1_gram55_left_eq : splitChild? row12112Orientation.signs box12112_1_gram1_right 0 0 2 8 (-109151191377454) false = box12112_1_gram55_left := by decide +kernel

def box12112_1_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram1_right 0 0 2 8 (-109151191377454) true).map Grid.toRows)
def box12112_1_gram55_right : Option (Grid 12) := box12112_1_gram55_rightRows.map Grid.ofRows
theorem box12112_1_gram55_right_eq : splitChild? row12112Orientation.signs box12112_1_gram1_right 0 0 2 8 (-109151191377454) true = box12112_1_gram55_right := by decide +kernel

def box12112_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram55_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_1_gram56_run0 : Option (Grid 12) := box12112_1_gram56_run0Rows.map Grid.ofRows
theorem box12112_1_gram56_run0_eq : (box12112_1_gram55_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_1_gram56_run0 := by decide +kernel

theorem box12112_1_gram56_run : box12112_1_gram55_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_1_gram56_run0 :=
  box12112_1_gram56_run0_eq

def box12112_1_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram56_run0 0 0 2 3 (77291723406200) false).map Grid.toRows)
def box12112_1_gram56_left : Option (Grid 12) := box12112_1_gram56_leftRows.map Grid.ofRows
theorem box12112_1_gram56_left_eq : splitChild? row12112Orientation.signs box12112_1_gram56_run0 0 0 2 3 (77291723406200) false = box12112_1_gram56_left := by decide +kernel

def box12112_1_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram56_run0 0 0 2 3 (77291723406200) true).map Grid.toRows)
def box12112_1_gram56_right : Option (Grid 12) := box12112_1_gram56_rightRows.map Grid.ofRows
theorem box12112_1_gram56_right_eq : splitChild? row12112Orientation.signs box12112_1_gram56_run0 0 0 2 3 (77291723406200) true = box12112_1_gram56_right := by decide +kernel

def box12112_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram56_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_1_gram57_run0 : Option (Grid 12) := box12112_1_gram57_run0Rows.map Grid.ofRows
theorem box12112_1_gram57_run0_eq : (box12112_1_gram56_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_1_gram57_run0 := by decide +kernel

theorem box12112_1_gram57_run : box12112_1_gram56_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_1_gram57_run0 :=
  box12112_1_gram57_run0_eq

def box12112_1_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram57_run0 0 0 3 6 (-38713102795591) false).map Grid.toRows)
def box12112_1_gram57_left : Option (Grid 12) := box12112_1_gram57_leftRows.map Grid.ofRows
theorem box12112_1_gram57_left_eq : splitChild? row12112Orientation.signs box12112_1_gram57_run0 0 0 3 6 (-38713102795591) false = box12112_1_gram57_left := by decide +kernel

def box12112_1_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram57_run0 0 0 3 6 (-38713102795591) true).map Grid.toRows)
def box12112_1_gram57_right : Option (Grid 12) := box12112_1_gram57_rightRows.map Grid.ofRows
theorem box12112_1_gram57_right_eq : splitChild? row12112Orientation.signs box12112_1_gram57_run0 0 0 3 6 (-38713102795591) true = box12112_1_gram57_right := by decide +kernel

def box12112_1_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram57_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_1_gram99_run0 : Option (Grid 12) := box12112_1_gram99_run0Rows.map Grid.ofRows
theorem box12112_1_gram99_run0_eq : (box12112_1_gram57_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_1_gram99_run0 := by decide +kernel

theorem box12112_1_gram99_run : box12112_1_gram57_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_1_gram99_run0 :=
  box12112_1_gram99_run0_eq

def box12112_1_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram99_run0 0 0 2 8 (-156654255211450) false).map Grid.toRows)
def box12112_1_gram99_left : Option (Grid 12) := box12112_1_gram99_leftRows.map Grid.ofRows
theorem box12112_1_gram99_left_eq : splitChild? row12112Orientation.signs box12112_1_gram99_run0 0 0 2 8 (-156654255211450) false = box12112_1_gram99_left := by decide +kernel

def box12112_1_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram99_run0 0 0 2 8 (-156654255211450) true).map Grid.toRows)
def box12112_1_gram99_right : Option (Grid 12) := box12112_1_gram99_rightRows.map Grid.ofRows
theorem box12112_1_gram99_right_eq : splitChild? row12112Orientation.signs box12112_1_gram99_run0 0 0 2 8 (-156654255211450) true = box12112_1_gram99_right := by decide +kernel

def box12112_1_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram99_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
def box12112_1_gram100_run0 : Option (Grid 12) := box12112_1_gram100_run0Rows.map Grid.ofRows
theorem box12112_1_gram100_run0_eq : (box12112_1_gram99_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_1_gram100_run0 := by decide +kernel

theorem box12112_1_gram100_run : box12112_1_gram99_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_1_gram100_run0 :=
  box12112_1_gram100_run0_eq

def box12112_1_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram100_run0 0 0 2 3 (45718393557831) false).map Grid.toRows)
def box12112_1_gram100_left : Option (Grid 12) := box12112_1_gram100_leftRows.map Grid.ofRows
theorem box12112_1_gram100_left_eq : splitChild? row12112Orientation.signs box12112_1_gram100_run0 0 0 2 3 (45718393557831) false = box12112_1_gram100_left := by decide +kernel

def box12112_1_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram100_run0 0 0 2 3 (45718393557831) true).map Grid.toRows)
def box12112_1_gram100_right : Option (Grid 12) := box12112_1_gram100_rightRows.map Grid.ofRows
theorem box12112_1_gram100_right_eq : splitChild? row12112Orientation.signs box12112_1_gram100_run0 0 0 2 3 (45718393557831) true = box12112_1_gram100_right := by decide +kernel

def box12112_1_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram100_left.bind (run row12112Orientation.signs 2 0x86322130))).map Grid.toRows)
def box12112_1_gram101_run0 : Option (Grid 12) := box12112_1_gram101_run0Rows.map Grid.ofRows
theorem box12112_1_gram101_run0_eq : (box12112_1_gram100_left.bind (run row12112Orientation.signs 2 0x86322130)) = box12112_1_gram101_run0 := by decide +kernel

theorem box12112_1_gram101_run : box12112_1_gram100_left.bind (run row12112Orientation.signs 2 0x86322130) = box12112_1_gram101_run0 :=
  box12112_1_gram101_run0_eq

def box12112_1_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram101_run0 0 0 3 6 (-14426060611487) false).map Grid.toRows)
def box12112_1_gram101_left : Option (Grid 12) := box12112_1_gram101_leftRows.map Grid.ofRows
theorem box12112_1_gram101_left_eq : splitChild? row12112Orientation.signs box12112_1_gram101_run0 0 0 3 6 (-14426060611487) false = box12112_1_gram101_left := by decide +kernel

def box12112_1_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram101_run0 0 0 3 6 (-14426060611487) true).map Grid.toRows)
def box12112_1_gram101_right : Option (Grid 12) := box12112_1_gram101_rightRows.map Grid.ofRows
theorem box12112_1_gram101_right_eq : splitChild? row12112Orientation.signs box12112_1_gram101_run0 0 0 3 6 (-14426060611487) true = box12112_1_gram101_right := by decide +kernel

theorem box12112_1_gram169_run : box12112_1_gram55_right.bind (run row12112Orientation.signs 0 0x0) = box12112_1_gram55_right :=
  run_from_zero row12112Orientation.signs 0 box12112_1_gram55_right

def box12112_1_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram55_right 0 0 2 3 (81044436923085) false).map Grid.toRows)
def box12112_1_gram169_left : Option (Grid 12) := box12112_1_gram169_leftRows.map Grid.ofRows
theorem box12112_1_gram169_left_eq : splitChild? row12112Orientation.signs box12112_1_gram55_right 0 0 2 3 (81044436923085) false = box12112_1_gram169_left := by decide +kernel

def box12112_1_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram55_right 0 0 2 3 (81044436923085) true).map Grid.toRows)
def box12112_1_gram169_right : Option (Grid 12) := box12112_1_gram169_rightRows.map Grid.ofRows
theorem box12112_1_gram169_right_eq : splitChild? row12112Orientation.signs box12112_1_gram55_right 0 0 2 3 (81044436923085) true = box12112_1_gram169_right := by decide +kernel

theorem box12112_1_gram244_run : box12112_1_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_1_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_1_gram0_right

def box12112_1_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram0_right 0 0 3 6 (107009150309031) false).map Grid.toRows)
def box12112_1_gram244_left : Option (Grid 12) := box12112_1_gram244_leftRows.map Grid.ofRows
theorem box12112_1_gram244_left_eq : splitChild? row12112Orientation.signs box12112_1_gram0_right 0 0 3 6 (107009150309031) false = box12112_1_gram244_left := by decide +kernel

def box12112_1_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram0_right 0 0 3 6 (107009150309031) true).map Grid.toRows)
def box12112_1_gram244_right : Option (Grid 12) := box12112_1_gram244_rightRows.map Grid.ofRows
theorem box12112_1_gram244_right_eq : splitChild? row12112Orientation.signs box12112_1_gram0_right 0 0 3 6 (107009150309031) true = box12112_1_gram244_right := by decide +kernel

theorem box12112_1_gram245_run : box12112_1_gram244_left.bind (run row12112Orientation.signs 0 0x0) = box12112_1_gram244_left :=
  run_from_zero row12112Orientation.signs 0 box12112_1_gram244_left

def box12112_1_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram244_left 0 0 2 8 (-109151191377454) false).map Grid.toRows)
def box12112_1_gram245_left : Option (Grid 12) := box12112_1_gram245_leftRows.map Grid.ofRows
theorem box12112_1_gram245_left_eq : splitChild? row12112Orientation.signs box12112_1_gram244_left 0 0 2 8 (-109151191377454) false = box12112_1_gram245_left := by decide +kernel

def box12112_1_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram244_left 0 0 2 8 (-109151191377454) true).map Grid.toRows)
def box12112_1_gram245_right : Option (Grid 12) := box12112_1_gram245_rightRows.map Grid.ofRows
theorem box12112_1_gram245_right_eq : splitChild? row12112Orientation.signs box12112_1_gram244_left 0 0 2 8 (-109151191377454) true = box12112_1_gram245_right := by decide +kernel

theorem box12112_1_gram246_run : box12112_1_gram245_left.bind (run row12112Orientation.signs 0 0x0) = box12112_1_gram245_left :=
  run_from_zero row12112Orientation.signs 0 box12112_1_gram245_left

def box12112_1_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram245_left 0 0 2 3 (77291723406200) false).map Grid.toRows)
def box12112_1_gram246_left : Option (Grid 12) := box12112_1_gram246_leftRows.map Grid.ofRows
theorem box12112_1_gram246_left_eq : splitChild? row12112Orientation.signs box12112_1_gram245_left 0 0 2 3 (77291723406200) false = box12112_1_gram246_left := by decide +kernel

def box12112_1_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram245_left 0 0 2 3 (77291723406200) true).map Grid.toRows)
def box12112_1_gram246_right : Option (Grid 12) := box12112_1_gram246_rightRows.map Grid.ofRows
theorem box12112_1_gram246_right_eq : splitChild? row12112Orientation.signs box12112_1_gram245_left 0 0 2 3 (77291723406200) true = box12112_1_gram246_right := by decide +kernel

theorem box12112_1_gram247_run : box12112_1_gram246_left.bind (run row12112Orientation.signs 0 0x0) = box12112_1_gram246_left :=
  run_from_zero row12112Orientation.signs 0 box12112_1_gram246_left

def box12112_1_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram246_left 0 0 3 6 (58435065940824) false).map Grid.toRows)
def box12112_1_gram247_left : Option (Grid 12) := box12112_1_gram247_leftRows.map Grid.ofRows
theorem box12112_1_gram247_left_eq : splitChild? row12112Orientation.signs box12112_1_gram246_left 0 0 3 6 (58435065940824) false = box12112_1_gram247_left := by decide +kernel

def box12112_1_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram246_left 0 0 3 6 (58435065940824) true).map Grid.toRows)
def box12112_1_gram247_right : Option (Grid 12) := box12112_1_gram247_rightRows.map Grid.ofRows
theorem box12112_1_gram247_right_eq : splitChild? row12112Orientation.signs box12112_1_gram246_left 0 0 3 6 (58435065940824) true = box12112_1_gram247_right := by decide +kernel

def box12112_1_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram247_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_1_gram248_run0 : Option (Grid 12) := box12112_1_gram248_run0Rows.map Grid.ofRows
theorem box12112_1_gram248_run0_eq : (box12112_1_gram247_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_1_gram248_run0 := by decide +kernel

theorem box12112_1_gram248_run : box12112_1_gram247_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_1_gram248_run0 :=
  box12112_1_gram248_run0_eq

def box12112_1_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram248_run0 0 0 2 8 (-156654255211450) false).map Grid.toRows)
def box12112_1_gram248_left : Option (Grid 12) := box12112_1_gram248_leftRows.map Grid.ofRows
theorem box12112_1_gram248_left_eq : splitChild? row12112Orientation.signs box12112_1_gram248_run0 0 0 2 8 (-156654255211450) false = box12112_1_gram248_left := by decide +kernel

def box12112_1_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram248_run0 0 0 2 8 (-156654255211450) true).map Grid.toRows)
def box12112_1_gram248_right : Option (Grid 12) := box12112_1_gram248_rightRows.map Grid.ofRows
theorem box12112_1_gram248_right_eq : splitChild? row12112Orientation.signs box12112_1_gram248_run0 0 0 2 8 (-156654255211450) true = box12112_1_gram248_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
