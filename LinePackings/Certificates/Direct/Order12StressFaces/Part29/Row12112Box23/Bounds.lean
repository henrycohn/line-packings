module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_23_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (208036396068240, 208221114021707)))).map Grid.toRows)
def box12112_23_start : Option (Grid 12) := box12112_23_startRows.map Grid.ofRows
theorem box12112_23_start_eq : (some (angleStart row12112Pattern row12112Cuts (208036396068240, 208221114021707))) = box12112_23_start := by decide +kernel

def box12112_23_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320))).map Grid.toRows)
def box12112_23_gram0_run0 : Option (Grid 12) := box12112_23_gram0_run0Rows.map Grid.ofRows
theorem box12112_23_gram0_run0_eq : (box12112_23_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320)) = box12112_23_gram0_run0 := by decide +kernel

theorem box12112_23_gram0_run : box12112_23_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320) = box12112_23_gram0_run0 :=
  box12112_23_gram0_run0_eq

def box12112_23_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram0_run0 0 0 3 6 (18842292551389) false).map Grid.toRows)
def box12112_23_gram0_left : Option (Grid 12) := box12112_23_gram0_leftRows.map Grid.ofRows
theorem box12112_23_gram0_left_eq : splitChild? row12112Orientation.signs box12112_23_gram0_run0 0 0 3 6 (18842292551389) false = box12112_23_gram0_left := by decide +kernel

def box12112_23_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram0_run0 0 0 3 6 (18842292551389) true).map Grid.toRows)
def box12112_23_gram0_right : Option (Grid 12) := box12112_23_gram0_rightRows.map Grid.ofRows
theorem box12112_23_gram0_right_eq : splitChild? row12112Orientation.signs box12112_23_gram0_run0 0 0 3 6 (18842292551389) true = box12112_23_gram0_right := by decide +kernel

theorem box12112_23_gram1_run : box12112_23_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram0_left

def box12112_23_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram0_left 0 0 3 6 (-75847118183770) false).map Grid.toRows)
def box12112_23_gram1_left : Option (Grid 12) := box12112_23_gram1_leftRows.map Grid.ofRows
theorem box12112_23_gram1_left_eq : splitChild? row12112Orientation.signs box12112_23_gram0_left 0 0 3 6 (-75847118183770) false = box12112_23_gram1_left := by decide +kernel

def box12112_23_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram0_left 0 0 3 6 (-75847118183770) true).map Grid.toRows)
def box12112_23_gram1_right : Option (Grid 12) := box12112_23_gram1_rightRows.map Grid.ofRows
theorem box12112_23_gram1_right_eq : splitChild? row12112Orientation.signs box12112_23_gram0_left 0 0 3 6 (-75847118183770) true = box12112_23_gram1_right := by decide +kernel

theorem box12112_23_gram73_run : box12112_23_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram1_right

def box12112_23_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram1_right 0 0 2 8 (-117131468762085) false).map Grid.toRows)
def box12112_23_gram73_left : Option (Grid 12) := box12112_23_gram73_leftRows.map Grid.ofRows
theorem box12112_23_gram73_left_eq : splitChild? row12112Orientation.signs box12112_23_gram1_right 0 0 2 8 (-117131468762085) false = box12112_23_gram73_left := by decide +kernel

def box12112_23_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram1_right 0 0 2 8 (-117131468762085) true).map Grid.toRows)
def box12112_23_gram73_right : Option (Grid 12) := box12112_23_gram73_rightRows.map Grid.ofRows
theorem box12112_23_gram73_right_eq : splitChild? row12112Orientation.signs box12112_23_gram1_right 0 0 2 8 (-117131468762085) true = box12112_23_gram73_right := by decide +kernel

theorem box12112_23_gram74_run : box12112_23_gram73_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram73_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram73_left

def box12112_23_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram73_left 0 0 2 3 (77789572959643) false).map Grid.toRows)
def box12112_23_gram74_left : Option (Grid 12) := box12112_23_gram74_leftRows.map Grid.ofRows
theorem box12112_23_gram74_left_eq : splitChild? row12112Orientation.signs box12112_23_gram73_left 0 0 2 3 (77789572959643) false = box12112_23_gram74_left := by decide +kernel

def box12112_23_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram73_left 0 0 2 3 (77789572959643) true).map Grid.toRows)
def box12112_23_gram74_right : Option (Grid 12) := box12112_23_gram74_rightRows.map Grid.ofRows
theorem box12112_23_gram74_right_eq : splitChild? row12112Orientation.signs box12112_23_gram73_left 0 0 2 3 (77789572959643) true = box12112_23_gram74_right := by decide +kernel

def box12112_23_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram74_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_23_gram75_run0 : Option (Grid 12) := box12112_23_gram75_run0Rows.map Grid.ofRows
theorem box12112_23_gram75_run0_eq : (box12112_23_gram74_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_23_gram75_run0 := by decide +kernel

theorem box12112_23_gram75_run : box12112_23_gram74_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_23_gram75_run0 :=
  box12112_23_gram75_run0_eq

def box12112_23_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram75_run0 0 0 3 6 (-28502412816191) false).map Grid.toRows)
def box12112_23_gram75_left : Option (Grid 12) := box12112_23_gram75_leftRows.map Grid.ofRows
theorem box12112_23_gram75_left_eq : splitChild? row12112Orientation.signs box12112_23_gram75_run0 0 0 3 6 (-28502412816191) false = box12112_23_gram75_left := by decide +kernel

def box12112_23_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram75_run0 0 0 3 6 (-28502412816191) true).map Grid.toRows)
def box12112_23_gram75_right : Option (Grid 12) := box12112_23_gram75_rightRows.map Grid.ofRows
theorem box12112_23_gram75_right_eq : splitChild? row12112Orientation.signs box12112_23_gram75_run0 0 0 3 6 (-28502412816191) true = box12112_23_gram75_right := by decide +kernel

theorem box12112_23_gram76_run : box12112_23_gram75_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram75_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram75_left

def box12112_23_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram75_left 0 0 2 8 (-162033412106267) false).map Grid.toRows)
def box12112_23_gram76_left : Option (Grid 12) := box12112_23_gram76_leftRows.map Grid.ofRows
theorem box12112_23_gram76_left_eq : splitChild? row12112Orientation.signs box12112_23_gram75_left 0 0 2 8 (-162033412106267) false = box12112_23_gram76_left := by decide +kernel

def box12112_23_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram75_left 0 0 2 8 (-162033412106267) true).map Grid.toRows)
def box12112_23_gram76_right : Option (Grid 12) := box12112_23_gram76_rightRows.map Grid.ofRows
theorem box12112_23_gram76_right_eq : splitChild? row12112Orientation.signs box12112_23_gram75_left 0 0 2 8 (-162033412106267) true = box12112_23_gram76_right := by decide +kernel

theorem box12112_23_gram90_run : box12112_23_gram76_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram76_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram76_right

def box12112_23_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram76_right 0 0 2 3 (51915698231052) false).map Grid.toRows)
def box12112_23_gram90_left : Option (Grid 12) := box12112_23_gram90_leftRows.map Grid.ofRows
theorem box12112_23_gram90_left_eq : splitChild? row12112Orientation.signs box12112_23_gram76_right 0 0 2 3 (51915698231052) false = box12112_23_gram90_left := by decide +kernel

def box12112_23_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram76_right 0 0 2 3 (51915698231052) true).map Grid.toRows)
def box12112_23_gram90_right : Option (Grid 12) := box12112_23_gram90_rightRows.map Grid.ofRows
theorem box12112_23_gram90_right_eq : splitChild? row12112Orientation.signs box12112_23_gram76_right 0 0 2 3 (51915698231052) true = box12112_23_gram90_right := by decide +kernel

def box12112_23_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram90_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_23_gram91_run0 : Option (Grid 12) := box12112_23_gram91_run0Rows.map Grid.ofRows
theorem box12112_23_gram91_run0_eq : (box12112_23_gram90_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_23_gram91_run0 := by decide +kernel

theorem box12112_23_gram91_run : box12112_23_gram90_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_23_gram91_run0 :=
  box12112_23_gram91_run0_eq

def box12112_23_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram91_run0 0 0 3 6 (-52174765499981) false).map Grid.toRows)
def box12112_23_gram91_left : Option (Grid 12) := box12112_23_gram91_leftRows.map Grid.ofRows
theorem box12112_23_gram91_left_eq : splitChild? row12112Orientation.signs box12112_23_gram91_run0 0 0 3 6 (-52174765499981) false = box12112_23_gram91_left := by decide +kernel

def box12112_23_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram91_run0 0 0 3 6 (-52174765499981) true).map Grid.toRows)
def box12112_23_gram91_right : Option (Grid 12) := box12112_23_gram91_rightRows.map Grid.ofRows
theorem box12112_23_gram91_right_eq : splitChild? row12112Orientation.signs box12112_23_gram91_run0 0 0 3 6 (-52174765499981) true = box12112_23_gram91_right := by decide +kernel

def box12112_23_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram75_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_23_gram171_run0 : Option (Grid 12) := box12112_23_gram171_run0Rows.map Grid.ofRows
theorem box12112_23_gram171_run0_eq : (box12112_23_gram75_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_23_gram171_run0 := by decide +kernel

theorem box12112_23_gram171_run : box12112_23_gram75_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_23_gram171_run0 :=
  box12112_23_gram171_run0_eq

def box12112_23_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram171_run0 0 0 2 8 (-162676291391896) false).map Grid.toRows)
def box12112_23_gram171_left : Option (Grid 12) := box12112_23_gram171_leftRows.map Grid.ofRows
theorem box12112_23_gram171_left_eq : splitChild? row12112Orientation.signs box12112_23_gram171_run0 0 0 2 8 (-162676291391896) false = box12112_23_gram171_left := by decide +kernel

def box12112_23_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram171_run0 0 0 2 8 (-162676291391896) true).map Grid.toRows)
def box12112_23_gram171_right : Option (Grid 12) := box12112_23_gram171_rightRows.map Grid.ofRows
theorem box12112_23_gram171_right_eq : splitChild? row12112Orientation.signs box12112_23_gram171_run0 0 0 2 8 (-162676291391896) true = box12112_23_gram171_right := by decide +kernel

theorem box12112_23_gram172_run : box12112_23_gram171_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram171_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram171_left

def box12112_23_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram171_left 0 0 3 6 (-4830060132401) false).map Grid.toRows)
def box12112_23_gram172_left : Option (Grid 12) := box12112_23_gram172_leftRows.map Grid.ofRows
theorem box12112_23_gram172_left_eq : splitChild? row12112Orientation.signs box12112_23_gram171_left 0 0 3 6 (-4830060132401) false = box12112_23_gram172_left := by decide +kernel

def box12112_23_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram171_left 0 0 3 6 (-4830060132401) true).map Grid.toRows)
def box12112_23_gram172_right : Option (Grid 12) := box12112_23_gram172_rightRows.map Grid.ofRows
theorem box12112_23_gram172_right_eq : splitChild? row12112Orientation.signs box12112_23_gram171_left 0 0 3 6 (-4830060132401) true = box12112_23_gram172_right := by decide +kernel

theorem box12112_23_gram219_run : box12112_23_gram171_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram171_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram171_right

def box12112_23_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram171_right 0 0 2 3 (51915698231052) false).map Grid.toRows)
def box12112_23_gram219_left : Option (Grid 12) := box12112_23_gram219_leftRows.map Grid.ofRows
theorem box12112_23_gram219_left_eq : splitChild? row12112Orientation.signs box12112_23_gram171_right 0 0 2 3 (51915698231052) false = box12112_23_gram219_left := by decide +kernel

def box12112_23_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram171_right 0 0 2 3 (51915698231052) true).map Grid.toRows)
def box12112_23_gram219_right : Option (Grid 12) := box12112_23_gram219_rightRows.map Grid.ofRows
theorem box12112_23_gram219_right_eq : splitChild? row12112Orientation.signs box12112_23_gram171_right 0 0 2 3 (51915698231052) true = box12112_23_gram219_right := by decide +kernel

def box12112_23_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram219_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_23_gram220_run0 : Option (Grid 12) := box12112_23_gram220_run0Rows.map Grid.ofRows
theorem box12112_23_gram220_run0_eq : (box12112_23_gram219_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_23_gram220_run0 := by decide +kernel

theorem box12112_23_gram220_run : box12112_23_gram219_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_23_gram220_run0 :=
  box12112_23_gram220_run0_eq

def box12112_23_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram220_run0 0 0 3 6 (-4830060132401) false).map Grid.toRows)
def box12112_23_gram220_left : Option (Grid 12) := box12112_23_gram220_leftRows.map Grid.ofRows
theorem box12112_23_gram220_left_eq : splitChild? row12112Orientation.signs box12112_23_gram220_run0 0 0 3 6 (-4830060132401) false = box12112_23_gram220_left := by decide +kernel

def box12112_23_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram220_run0 0 0 3 6 (-4830060132401) true).map Grid.toRows)
def box12112_23_gram220_right : Option (Grid 12) := box12112_23_gram220_rightRows.map Grid.ofRows
theorem box12112_23_gram220_right_eq : splitChild? row12112Orientation.signs box12112_23_gram220_run0 0 0 3 6 (-4830060132401) true = box12112_23_gram220_right := by decide +kernel

def box12112_23_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram220_left.bind (run row12112Orientation.signs 5 0x72635163516265326132))).map Grid.toRows)
def box12112_23_gram221_run0 : Option (Grid 12) := box12112_23_gram221_run0Rows.map Grid.ofRows
theorem box12112_23_gram221_run0_eq : (box12112_23_gram220_left.bind (run row12112Orientation.signs 5 0x72635163516265326132)) = box12112_23_gram221_run0 := by decide +kernel

theorem box12112_23_gram221_run : box12112_23_gram220_left.bind (run row12112Orientation.signs 5 0x72635163516265326132) = box12112_23_gram221_run0 :=
  box12112_23_gram221_run0_eq

def box12112_23_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram221_run0 0 0 2 8 (-139903880076991) false).map Grid.toRows)
def box12112_23_gram221_left : Option (Grid 12) := box12112_23_gram221_leftRows.map Grid.ofRows
theorem box12112_23_gram221_left_eq : splitChild? row12112Orientation.signs box12112_23_gram221_run0 0 0 2 8 (-139903880076991) false = box12112_23_gram221_left := by decide +kernel

def box12112_23_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram221_run0 0 0 2 8 (-139903880076991) true).map Grid.toRows)
def box12112_23_gram221_right : Option (Grid 12) := box12112_23_gram221_rightRows.map Grid.ofRows
theorem box12112_23_gram221_right_eq : splitChild? row12112Orientation.signs box12112_23_gram221_run0 0 0 2 8 (-139903880076991) true = box12112_23_gram221_right := by decide +kernel

def box12112_23_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram73_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_23_gram361_run0 : Option (Grid 12) := box12112_23_gram361_run0Rows.map Grid.ofRows
theorem box12112_23_gram361_run0_eq : (box12112_23_gram73_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_23_gram361_run0 := by decide +kernel

theorem box12112_23_gram361_run : box12112_23_gram73_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_23_gram361_run0 :=
  box12112_23_gram361_run0_eq

def box12112_23_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram361_run0 0 0 2 3 (89968337227060) false).map Grid.toRows)
def box12112_23_gram361_left : Option (Grid 12) := box12112_23_gram361_leftRows.map Grid.ofRows
theorem box12112_23_gram361_left_eq : splitChild? row12112Orientation.signs box12112_23_gram361_run0 0 0 2 3 (89968337227060) false = box12112_23_gram361_left := by decide +kernel

def box12112_23_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram361_run0 0 0 2 3 (89968337227060) true).map Grid.toRows)
def box12112_23_gram361_right : Option (Grid 12) := box12112_23_gram361_rightRows.map Grid.ofRows
theorem box12112_23_gram361_right_eq : splitChild? row12112Orientation.signs box12112_23_gram361_run0 0 0 2 3 (89968337227060) true = box12112_23_gram361_right := by decide +kernel

def box12112_23_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram361_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_23_gram362_run0 : Option (Grid 12) := box12112_23_gram362_run0Rows.map Grid.ofRows
theorem box12112_23_gram362_run0_eq : (box12112_23_gram361_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_23_gram362_run0 := by decide +kernel

theorem box12112_23_gram362_run : box12112_23_gram361_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_23_gram362_run0 :=
  box12112_23_gram362_run0_eq

def box12112_23_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram362_run0 0 0 3 6 (-28502412816191) false).map Grid.toRows)
def box12112_23_gram362_left : Option (Grid 12) := box12112_23_gram362_leftRows.map Grid.ofRows
theorem box12112_23_gram362_left_eq : splitChild? row12112Orientation.signs box12112_23_gram362_run0 0 0 3 6 (-28502412816191) false = box12112_23_gram362_left := by decide +kernel

def box12112_23_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram362_run0 0 0 3 6 (-28502412816191) true).map Grid.toRows)
def box12112_23_gram362_right : Option (Grid 12) := box12112_23_gram362_rightRows.map Grid.ofRows
theorem box12112_23_gram362_right_eq : splitChild? row12112Orientation.signs box12112_23_gram362_run0 0 0 3 6 (-28502412816191) true = box12112_23_gram362_right := by decide +kernel

def box12112_23_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram362_left.bind (run row12112Orientation.signs 2 0xb2637263))).map Grid.toRows)
def box12112_23_gram363_run0 : Option (Grid 12) := box12112_23_gram363_run0Rows.map Grid.ofRows
theorem box12112_23_gram363_run0_eq : (box12112_23_gram362_left.bind (run row12112Orientation.signs 2 0xb2637263)) = box12112_23_gram363_run0 := by decide +kernel

theorem box12112_23_gram363_run : box12112_23_gram362_left.bind (run row12112Orientation.signs 2 0xb2637263) = box12112_23_gram363_run0 :=
  box12112_23_gram363_run0_eq

def box12112_23_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram363_run0 0 0 2 8 (-71586646132274) false).map Grid.toRows)
def box12112_23_gram363_left : Option (Grid 12) := box12112_23_gram363_leftRows.map Grid.ofRows
theorem box12112_23_gram363_left_eq : splitChild? row12112Orientation.signs box12112_23_gram363_run0 0 0 2 8 (-71586646132274) false = box12112_23_gram363_left := by decide +kernel

def box12112_23_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram363_run0 0 0 2 8 (-71586646132274) true).map Grid.toRows)
def box12112_23_gram363_right : Option (Grid 12) := box12112_23_gram363_rightRows.map Grid.ofRows
theorem box12112_23_gram363_right_eq : splitChild? row12112Orientation.signs box12112_23_gram363_run0 0 0 2 8 (-71586646132274) true = box12112_23_gram363_right := by decide +kernel

theorem box12112_23_gram364_run : box12112_23_gram363_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram363_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram363_left

def box12112_23_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram363_left 0 0 2 3 (58005080364761) false).map Grid.toRows)
def box12112_23_gram364_left : Option (Grid 12) := box12112_23_gram364_leftRows.map Grid.ofRows
theorem box12112_23_gram364_left_eq : splitChild? row12112Orientation.signs box12112_23_gram363_left 0 0 2 3 (58005080364761) false = box12112_23_gram364_left := by decide +kernel

def box12112_23_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram363_left 0 0 2 3 (58005080364761) true).map Grid.toRows)
def box12112_23_gram364_right : Option (Grid 12) := box12112_23_gram364_rightRows.map Grid.ofRows
theorem box12112_23_gram364_right_eq : splitChild? row12112Orientation.signs box12112_23_gram363_left 0 0 2 3 (58005080364761) true = box12112_23_gram364_right := by decide +kernel

def box12112_23_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram362_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_23_gram448_run0 : Option (Grid 12) := box12112_23_gram448_run0Rows.map Grid.ofRows
theorem box12112_23_gram448_run0_eq : (box12112_23_gram362_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_23_gram448_run0 := by decide +kernel

theorem box12112_23_gram448_run : box12112_23_gram362_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_23_gram448_run0 :=
  box12112_23_gram448_run0_eq

def box12112_23_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram448_run0 0 0 2 8 (-71586646132274) false).map Grid.toRows)
def box12112_23_gram448_left : Option (Grid 12) := box12112_23_gram448_leftRows.map Grid.ofRows
theorem box12112_23_gram448_left_eq : splitChild? row12112Orientation.signs box12112_23_gram448_run0 0 0 2 8 (-71586646132274) false = box12112_23_gram448_left := by decide +kernel

def box12112_23_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram448_run0 0 0 2 8 (-71586646132274) true).map Grid.toRows)
def box12112_23_gram448_right : Option (Grid 12) := box12112_23_gram448_rightRows.map Grid.ofRows
theorem box12112_23_gram448_right_eq : splitChild? row12112Orientation.signs box12112_23_gram448_run0 0 0 2 8 (-71586646132274) true = box12112_23_gram448_right := by decide +kernel

theorem box12112_23_gram449_run : box12112_23_gram448_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram448_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram448_left

def box12112_23_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram448_left 0 0 2 3 (58005080364761) false).map Grid.toRows)
def box12112_23_gram449_left : Option (Grid 12) := box12112_23_gram449_leftRows.map Grid.ofRows
theorem box12112_23_gram449_left_eq : splitChild? row12112Orientation.signs box12112_23_gram448_left 0 0 2 3 (58005080364761) false = box12112_23_gram449_left := by decide +kernel

def box12112_23_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram448_left 0 0 2 3 (58005080364761) true).map Grid.toRows)
def box12112_23_gram449_right : Option (Grid 12) := box12112_23_gram449_rightRows.map Grid.ofRows
theorem box12112_23_gram449_right_eq : splitChild? row12112Orientation.signs box12112_23_gram448_left 0 0 2 3 (58005080364761) true = box12112_23_gram449_right := by decide +kernel

def box12112_23_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram449_right.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_23_gram465_run0 : Option (Grid 12) := box12112_23_gram465_run0Rows.map Grid.ofRows
theorem box12112_23_gram465_run0_eq : (box12112_23_gram449_right.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_23_gram465_run0 := by decide +kernel

theorem box12112_23_gram465_run : box12112_23_gram449_right.bind (run row12112Orientation.signs 2 0x61306032) = box12112_23_gram465_run0 :=
  box12112_23_gram465_run0_eq

def box12112_23_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram465_run0 0 0 3 6 (-4830060132401) false).map Grid.toRows)
def box12112_23_gram465_left : Option (Grid 12) := box12112_23_gram465_leftRows.map Grid.ofRows
theorem box12112_23_gram465_left_eq : splitChild? row12112Orientation.signs box12112_23_gram465_run0 0 0 3 6 (-4830060132401) false = box12112_23_gram465_left := by decide +kernel

def box12112_23_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram465_run0 0 0 3 6 (-4830060132401) true).map Grid.toRows)
def box12112_23_gram465_right : Option (Grid 12) := box12112_23_gram465_rightRows.map Grid.ofRows
theorem box12112_23_gram465_right_eq : splitChild? row12112Orientation.signs box12112_23_gram465_run0 0 0 3 6 (-4830060132401) true = box12112_23_gram465_right := by decide +kernel

theorem box12112_23_gram588_run : box12112_23_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram0_right

def box12112_23_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram0_right 0 0 3 6 (113531703286548) false).map Grid.toRows)
def box12112_23_gram588_left : Option (Grid 12) := box12112_23_gram588_leftRows.map Grid.ofRows
theorem box12112_23_gram588_left_eq : splitChild? row12112Orientation.signs box12112_23_gram0_right 0 0 3 6 (113531703286548) false = box12112_23_gram588_left := by decide +kernel

def box12112_23_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram0_right 0 0 3 6 (113531703286548) true).map Grid.toRows)
def box12112_23_gram588_right : Option (Grid 12) := box12112_23_gram588_rightRows.map Grid.ofRows
theorem box12112_23_gram588_right_eq : splitChild? row12112Orientation.signs box12112_23_gram0_right 0 0 3 6 (113531703286548) true = box12112_23_gram588_right := by decide +kernel

def box12112_23_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram588_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
def box12112_23_gram589_run0 : Option (Grid 12) := box12112_23_gram589_run0Rows.map Grid.ofRows
theorem box12112_23_gram589_run0_eq : (box12112_23_gram588_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_23_gram589_run0 := by decide +kernel

theorem box12112_23_gram589_run : box12112_23_gram588_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_23_gram589_run0 :=
  box12112_23_gram589_run0_eq

def box12112_23_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram589_run0 0 0 2 8 (-117131468762085) false).map Grid.toRows)
def box12112_23_gram589_left : Option (Grid 12) := box12112_23_gram589_leftRows.map Grid.ofRows
theorem box12112_23_gram589_left_eq : splitChild? row12112Orientation.signs box12112_23_gram589_run0 0 0 2 8 (-117131468762085) false = box12112_23_gram589_left := by decide +kernel

def box12112_23_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram589_run0 0 0 2 8 (-117131468762085) true).map Grid.toRows)
def box12112_23_gram589_right : Option (Grid 12) := box12112_23_gram589_rightRows.map Grid.ofRows
theorem box12112_23_gram589_right_eq : splitChild? row12112Orientation.signs box12112_23_gram589_run0 0 0 2 8 (-117131468762085) true = box12112_23_gram589_right := by decide +kernel

theorem box12112_23_gram590_run : box12112_23_gram589_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram589_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram589_left

def box12112_23_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram589_left 0 0 2 3 (77789572959643) false).map Grid.toRows)
def box12112_23_gram590_left : Option (Grid 12) := box12112_23_gram590_leftRows.map Grid.ofRows
theorem box12112_23_gram590_left_eq : splitChild? row12112Orientation.signs box12112_23_gram589_left 0 0 2 3 (77789572959643) false = box12112_23_gram590_left := by decide +kernel

def box12112_23_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram589_left 0 0 2 3 (77789572959643) true).map Grid.toRows)
def box12112_23_gram590_right : Option (Grid 12) := box12112_23_gram590_rightRows.map Grid.ofRows
theorem box12112_23_gram590_right_eq : splitChild? row12112Orientation.signs box12112_23_gram589_left 0 0 2 3 (77789572959643) true = box12112_23_gram590_right := by decide +kernel

theorem box12112_23_gram591_run : box12112_23_gram590_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram590_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram590_left

def box12112_23_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram590_left 0 0 3 6 (66186997918968) false).map Grid.toRows)
def box12112_23_gram591_left : Option (Grid 12) := box12112_23_gram591_leftRows.map Grid.ofRows
theorem box12112_23_gram591_left_eq : splitChild? row12112Orientation.signs box12112_23_gram590_left 0 0 3 6 (66186997918968) false = box12112_23_gram591_left := by decide +kernel

def box12112_23_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram590_left 0 0 3 6 (66186997918968) true).map Grid.toRows)
def box12112_23_gram591_right : Option (Grid 12) := box12112_23_gram591_rightRows.map Grid.ofRows
theorem box12112_23_gram591_right_eq : splitChild? row12112Orientation.signs box12112_23_gram590_left 0 0 3 6 (66186997918968) true = box12112_23_gram591_right := by decide +kernel

def box12112_23_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram591_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_23_gram592_run0 : Option (Grid 12) := box12112_23_gram592_run0Rows.map Grid.ofRows
theorem box12112_23_gram592_run0_eq : (box12112_23_gram591_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_23_gram592_run0 := by decide +kernel

theorem box12112_23_gram592_run : box12112_23_gram591_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_23_gram592_run0 :=
  box12112_23_gram592_run0_eq

def box12112_23_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram592_run0 0 0 2 8 (-162676291391896) false).map Grid.toRows)
def box12112_23_gram592_left : Option (Grid 12) := box12112_23_gram592_leftRows.map Grid.ofRows
theorem box12112_23_gram592_left_eq : splitChild? row12112Orientation.signs box12112_23_gram592_run0 0 0 2 8 (-162676291391896) false = box12112_23_gram592_left := by decide +kernel

def box12112_23_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram592_run0 0 0 2 8 (-162676291391896) true).map Grid.toRows)
def box12112_23_gram592_right : Option (Grid 12) := box12112_23_gram592_rightRows.map Grid.ofRows
theorem box12112_23_gram592_right_eq : splitChild? row12112Orientation.signs box12112_23_gram592_run0 0 0 2 8 (-162676291391896) true = box12112_23_gram592_right := by decide +kernel

theorem box12112_23_gram624_run : box12112_23_gram592_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram592_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram592_right

def box12112_23_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram592_right 0 0 2 3 (51915698231052) false).map Grid.toRows)
def box12112_23_gram624_left : Option (Grid 12) := box12112_23_gram624_leftRows.map Grid.ofRows
theorem box12112_23_gram624_left_eq : splitChild? row12112Orientation.signs box12112_23_gram592_right 0 0 2 3 (51915698231052) false = box12112_23_gram624_left := by decide +kernel

def box12112_23_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram592_right 0 0 2 3 (51915698231052) true).map Grid.toRows)
def box12112_23_gram624_right : Option (Grid 12) := box12112_23_gram624_rightRows.map Grid.ofRows
theorem box12112_23_gram624_right_eq : splitChild? row12112Orientation.signs box12112_23_gram592_right 0 0 2 3 (51915698231052) true = box12112_23_gram624_right := by decide +kernel

def box12112_23_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram624_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_23_gram625_run0 : Option (Grid 12) := box12112_23_gram625_run0Rows.map Grid.ofRows
theorem box12112_23_gram625_run0_eq : (box12112_23_gram624_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_23_gram625_run0 := by decide +kernel

theorem box12112_23_gram625_run : box12112_23_gram624_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_23_gram625_run0 :=
  box12112_23_gram625_run0_eq

def box12112_23_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram625_run0 0 0 3 6 (42514645235178) false).map Grid.toRows)
def box12112_23_gram625_left : Option (Grid 12) := box12112_23_gram625_leftRows.map Grid.ofRows
theorem box12112_23_gram625_left_eq : splitChild? row12112Orientation.signs box12112_23_gram625_run0 0 0 3 6 (42514645235178) false = box12112_23_gram625_left := by decide +kernel

def box12112_23_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram625_run0 0 0 3 6 (42514645235178) true).map Grid.toRows)
def box12112_23_gram625_right : Option (Grid 12) := box12112_23_gram625_rightRows.map Grid.ofRows
theorem box12112_23_gram625_right_eq : splitChild? row12112Orientation.signs box12112_23_gram625_run0 0 0 3 6 (42514645235178) true = box12112_23_gram625_right := by decide +kernel

def box12112_23_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram624_right.bind (run row12112Orientation.signs 3 0x728342532130))).map Grid.toRows)
def box12112_23_gram680_run0 : Option (Grid 12) := box12112_23_gram680_run0Rows.map Grid.ofRows
theorem box12112_23_gram680_run0_eq : (box12112_23_gram624_right.bind (run row12112Orientation.signs 3 0x728342532130)) = box12112_23_gram680_run0 := by decide +kernel

theorem box12112_23_gram680_run : box12112_23_gram624_right.bind (run row12112Orientation.signs 3 0x728342532130) = box12112_23_gram680_run0 :=
  box12112_23_gram680_run0_eq

def box12112_23_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram680_run0 0 0 3 6 (42514645235178) false).map Grid.toRows)
def box12112_23_gram680_left : Option (Grid 12) := box12112_23_gram680_leftRows.map Grid.ofRows
theorem box12112_23_gram680_left_eq : splitChild? row12112Orientation.signs box12112_23_gram680_run0 0 0 3 6 (42514645235178) false = box12112_23_gram680_left := by decide +kernel

def box12112_23_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram680_run0 0 0 3 6 (42514645235178) true).map Grid.toRows)
def box12112_23_gram680_right : Option (Grid 12) := box12112_23_gram680_rightRows.map Grid.ofRows
theorem box12112_23_gram680_right_eq : splitChild? row12112Orientation.signs box12112_23_gram680_run0 0 0 3 6 (42514645235178) true = box12112_23_gram680_right := by decide +kernel

def box12112_23_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram591_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_23_gram741_run0 : Option (Grid 12) := box12112_23_gram741_run0Rows.map Grid.ofRows
theorem box12112_23_gram741_run0_eq : (box12112_23_gram591_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_23_gram741_run0 := by decide +kernel

theorem box12112_23_gram741_run : box12112_23_gram591_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_23_gram741_run0 :=
  box12112_23_gram741_run0_eq

def box12112_23_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram741_run0 0 0 2 8 (-162676291391896) false).map Grid.toRows)
def box12112_23_gram741_left : Option (Grid 12) := box12112_23_gram741_leftRows.map Grid.ofRows
theorem box12112_23_gram741_left_eq : splitChild? row12112Orientation.signs box12112_23_gram741_run0 0 0 2 8 (-162676291391896) false = box12112_23_gram741_left := by decide +kernel

def box12112_23_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram741_run0 0 0 2 8 (-162676291391896) true).map Grid.toRows)
def box12112_23_gram741_right : Option (Grid 12) := box12112_23_gram741_rightRows.map Grid.ofRows
theorem box12112_23_gram741_right_eq : splitChild? row12112Orientation.signs box12112_23_gram741_run0 0 0 2 8 (-162676291391896) true = box12112_23_gram741_right := by decide +kernel

def box12112_23_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram741_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
def box12112_23_gram763_run0 : Option (Grid 12) := box12112_23_gram763_run0Rows.map Grid.ofRows
theorem box12112_23_gram763_run0_eq : (box12112_23_gram741_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_23_gram763_run0 := by decide +kernel

theorem box12112_23_gram763_run : box12112_23_gram741_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_23_gram763_run0 :=
  box12112_23_gram763_run0_eq

def box12112_23_gram763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram763_run0 0 0 2 3 (51915698231052) false).map Grid.toRows)
def box12112_23_gram763_left : Option (Grid 12) := box12112_23_gram763_leftRows.map Grid.ofRows
theorem box12112_23_gram763_left_eq : splitChild? row12112Orientation.signs box12112_23_gram763_run0 0 0 2 3 (51915698231052) false = box12112_23_gram763_left := by decide +kernel

def box12112_23_gram763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram763_run0 0 0 2 3 (51915698231052) true).map Grid.toRows)
def box12112_23_gram763_right : Option (Grid 12) := box12112_23_gram763_rightRows.map Grid.ofRows
theorem box12112_23_gram763_right_eq : splitChild? row12112Orientation.signs box12112_23_gram763_run0 0 0 2 3 (51915698231052) true = box12112_23_gram763_right := by decide +kernel

def box12112_23_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram763_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_23_gram773_run0 : Option (Grid 12) := box12112_23_gram773_run0Rows.map Grid.ofRows
theorem box12112_23_gram773_run0_eq : (box12112_23_gram763_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_23_gram773_run0 := by decide +kernel

theorem box12112_23_gram773_run : box12112_23_gram763_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_23_gram773_run0 :=
  box12112_23_gram773_run0_eq

def box12112_23_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram773_run0 0 0 3 6 (89859350602758) false).map Grid.toRows)
def box12112_23_gram773_left : Option (Grid 12) := box12112_23_gram773_leftRows.map Grid.ofRows
theorem box12112_23_gram773_left_eq : splitChild? row12112Orientation.signs box12112_23_gram773_run0 0 0 3 6 (89859350602758) false = box12112_23_gram773_left := by decide +kernel

def box12112_23_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram773_run0 0 0 3 6 (89859350602758) true).map Grid.toRows)
def box12112_23_gram773_right : Option (Grid 12) := box12112_23_gram773_rightRows.map Grid.ofRows
theorem box12112_23_gram773_right_eq : splitChild? row12112Orientation.signs box12112_23_gram773_run0 0 0 3 6 (89859350602758) true = box12112_23_gram773_right := by decide +kernel

def box12112_23_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram589_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_23_gram839_run0 : Option (Grid 12) := box12112_23_gram839_run0Rows.map Grid.ofRows
theorem box12112_23_gram839_run0_eq : (box12112_23_gram589_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_23_gram839_run0 := by decide +kernel

theorem box12112_23_gram839_run : box12112_23_gram589_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_23_gram839_run0 :=
  box12112_23_gram839_run0_eq

def box12112_23_gram839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram839_run0 0 0 2 3 (90138624586391) false).map Grid.toRows)
def box12112_23_gram839_left : Option (Grid 12) := box12112_23_gram839_leftRows.map Grid.ofRows
theorem box12112_23_gram839_left_eq : splitChild? row12112Orientation.signs box12112_23_gram839_run0 0 0 2 3 (90138624586391) false = box12112_23_gram839_left := by decide +kernel

def box12112_23_gram839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram839_run0 0 0 2 3 (90138624586391) true).map Grid.toRows)
def box12112_23_gram839_right : Option (Grid 12) := box12112_23_gram839_rightRows.map Grid.ofRows
theorem box12112_23_gram839_right_eq : splitChild? row12112Orientation.signs box12112_23_gram839_run0 0 0 2 3 (90138624586391) true = box12112_23_gram839_right := by decide +kernel

theorem box12112_23_gram840_run : box12112_23_gram839_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram839_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram839_left

def box12112_23_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram839_left 0 0 3 6 (66186997918968) false).map Grid.toRows)
def box12112_23_gram840_left : Option (Grid 12) := box12112_23_gram840_leftRows.map Grid.ofRows
theorem box12112_23_gram840_left_eq : splitChild? row12112Orientation.signs box12112_23_gram839_left 0 0 3 6 (66186997918968) false = box12112_23_gram840_left := by decide +kernel

def box12112_23_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram839_left 0 0 3 6 (66186997918968) true).map Grid.toRows)
def box12112_23_gram840_right : Option (Grid 12) := box12112_23_gram840_rightRows.map Grid.ofRows
theorem box12112_23_gram840_right_eq : splitChild? row12112Orientation.signs box12112_23_gram839_left 0 0 3 6 (66186997918968) true = box12112_23_gram840_right := by decide +kernel

def box12112_23_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram840_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_23_gram841_run0 : Option (Grid 12) := box12112_23_gram841_run0Rows.map Grid.ofRows
theorem box12112_23_gram841_run0_eq : (box12112_23_gram840_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_23_gram841_run0 := by decide +kernel

theorem box12112_23_gram841_run : box12112_23_gram840_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_23_gram841_run0 :=
  box12112_23_gram841_run0_eq

def box12112_23_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram841_run0 0 0 2 8 (-71586646132274) false).map Grid.toRows)
def box12112_23_gram841_left : Option (Grid 12) := box12112_23_gram841_leftRows.map Grid.ofRows
theorem box12112_23_gram841_left_eq : splitChild? row12112Orientation.signs box12112_23_gram841_run0 0 0 2 8 (-71586646132274) false = box12112_23_gram841_left := by decide +kernel

def box12112_23_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram841_run0 0 0 2 8 (-71586646132274) true).map Grid.toRows)
def box12112_23_gram841_right : Option (Grid 12) := box12112_23_gram841_rightRows.map Grid.ofRows
theorem box12112_23_gram841_right_eq : splitChild? row12112Orientation.signs box12112_23_gram841_run0 0 0 2 8 (-71586646132274) true = box12112_23_gram841_right := by decide +kernel

theorem box12112_23_gram842_run : box12112_23_gram841_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram841_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram841_left

def box12112_23_gram842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram841_left 0 0 2 3 (58090224044426) false).map Grid.toRows)
def box12112_23_gram842_left : Option (Grid 12) := box12112_23_gram842_leftRows.map Grid.ofRows
theorem box12112_23_gram842_left_eq : splitChild? row12112Orientation.signs box12112_23_gram841_left 0 0 2 3 (58090224044426) false = box12112_23_gram842_left := by decide +kernel

def box12112_23_gram842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram841_left 0 0 2 3 (58090224044426) true).map Grid.toRows)
def box12112_23_gram842_right : Option (Grid 12) := box12112_23_gram842_rightRows.map Grid.ofRows
theorem box12112_23_gram842_right_eq : splitChild? row12112Orientation.signs box12112_23_gram841_left 0 0 2 3 (58090224044426) true = box12112_23_gram842_right := by decide +kernel

theorem box12112_23_gram846_run : box12112_23_gram842_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram842_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram842_right

def box12112_23_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram842_right 0 0 3 6 (42514645235178) false).map Grid.toRows)
def box12112_23_gram846_left : Option (Grid 12) := box12112_23_gram846_leftRows.map Grid.ofRows
theorem box12112_23_gram846_left_eq : splitChild? row12112Orientation.signs box12112_23_gram842_right 0 0 3 6 (42514645235178) false = box12112_23_gram846_left := by decide +kernel

def box12112_23_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram842_right 0 0 3 6 (42514645235178) true).map Grid.toRows)
def box12112_23_gram846_right : Option (Grid 12) := box12112_23_gram846_rightRows.map Grid.ofRows
theorem box12112_23_gram846_right_eq : splitChild? row12112Orientation.signs box12112_23_gram842_right 0 0 3 6 (42514645235178) true = box12112_23_gram846_right := by decide +kernel

theorem box12112_23_gram990_run : box12112_23_gram588_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram588_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram588_right

def box12112_23_gram990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram588_right 0 0 2 8 (-117131468762085) false).map Grid.toRows)
def box12112_23_gram990_left : Option (Grid 12) := box12112_23_gram990_leftRows.map Grid.ofRows
theorem box12112_23_gram990_left_eq : splitChild? row12112Orientation.signs box12112_23_gram588_right 0 0 2 8 (-117131468762085) false = box12112_23_gram990_left := by decide +kernel

def box12112_23_gram990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram588_right 0 0 2 8 (-117131468762085) true).map Grid.toRows)
def box12112_23_gram990_right : Option (Grid 12) := box12112_23_gram990_rightRows.map Grid.ofRows
theorem box12112_23_gram990_right_eq : splitChild? row12112Orientation.signs box12112_23_gram588_right 0 0 2 8 (-117131468762085) true = box12112_23_gram990_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
