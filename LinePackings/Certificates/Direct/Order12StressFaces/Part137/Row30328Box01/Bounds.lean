module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (203972601091980, 204157319045446)))).map Grid.toRows)
def box30328_1_start : Option (Grid 12) := box30328_1_startRows.map Grid.ofRows
theorem box30328_1_start_eq : (some (angleStart row30328Pattern row30328Cuts (203972601091980, 204157319045446))) = box30328_1_start := by decide +kernel

def box30328_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_start.bind (run row30328Orientation.signs 1 0x6320))).map Grid.toRows)
def box30328_1_gram0_run0 : Option (Grid 12) := box30328_1_gram0_run0Rows.map Grid.ofRows
theorem box30328_1_gram0_run0_eq : (box30328_1_start.bind (run row30328Orientation.signs 1 0x6320)) = box30328_1_gram0_run0 := by decide +kernel

theorem box30328_1_gram0_run : box30328_1_start.bind (run row30328Orientation.signs 1 0x6320) = box30328_1_gram0_run0 :=
  box30328_1_gram0_run0_eq

def box30328_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram0_run0 0 0 0 5 (109151191377454) false).map Grid.toRows)
def box30328_1_gram0_left : Option (Grid 12) := box30328_1_gram0_leftRows.map Grid.ofRows
theorem box30328_1_gram0_left_eq : splitChild? row30328Orientation.signs box30328_1_gram0_run0 0 0 0 5 (109151191377454) false = box30328_1_gram0_left := by decide +kernel

def box30328_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram0_run0 0 0 0 5 (109151191377454) true).map Grid.toRows)
def box30328_1_gram0_right : Option (Grid 12) := box30328_1_gram0_rightRows.map Grid.ofRows
theorem box30328_1_gram0_right_eq : splitChild? row30328Orientation.signs box30328_1_gram0_run0 0 0 0 5 (109151191377454) true = box30328_1_gram0_right := by decide +kernel

def box30328_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram0_left.bind (run row30328Orientation.signs 4 0x3120a052b0512150))).map Grid.toRows)
def box30328_1_gram1_run0 : Option (Grid 12) := box30328_1_gram1_run0Rows.map Grid.ofRows
theorem box30328_1_gram1_run0_eq : (box30328_1_gram0_left.bind (run row30328Orientation.signs 4 0x3120a052b0512150)) = box30328_1_gram1_run0 := by decide +kernel

theorem box30328_1_gram1_run : box30328_1_gram0_left.bind (run row30328Orientation.signs 4 0x3120a052b0512150) = box30328_1_gram1_run0 :=
  box30328_1_gram1_run0_eq

def box30328_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram1_run0 0 0 0 7 (109151191377454) false).map Grid.toRows)
def box30328_1_gram1_left : Option (Grid 12) := box30328_1_gram1_leftRows.map Grid.ofRows
theorem box30328_1_gram1_left_eq : splitChild? row30328Orientation.signs box30328_1_gram1_run0 0 0 0 7 (109151191377454) false = box30328_1_gram1_left := by decide +kernel

def box30328_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram1_run0 0 0 0 7 (109151191377454) true).map Grid.toRows)
def box30328_1_gram1_right : Option (Grid 12) := box30328_1_gram1_rightRows.map Grid.ofRows
theorem box30328_1_gram1_right_eq : splitChild? row30328Orientation.signs box30328_1_gram1_run0 0 0 0 7 (109151191377454) true = box30328_1_gram1_right := by decide +kernel

def box30328_1_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram0_right.bind (run row30328Orientation.signs 1 0x4051))).map Grid.toRows)
def box30328_1_gram86_run0 : Option (Grid 12) := box30328_1_gram86_run0Rows.map Grid.ofRows
theorem box30328_1_gram86_run0_eq : (box30328_1_gram0_right.bind (run row30328Orientation.signs 1 0x4051)) = box30328_1_gram86_run0 := by decide +kernel

theorem box30328_1_gram86_run : box30328_1_gram0_right.bind (run row30328Orientation.signs 1 0x4051) = box30328_1_gram86_run0 :=
  box30328_1_gram86_run0_eq

def box30328_1_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram86_run0 0 0 0 7 (109151191377454) false).map Grid.toRows)
def box30328_1_gram86_left : Option (Grid 12) := box30328_1_gram86_leftRows.map Grid.ofRows
theorem box30328_1_gram86_left_eq : splitChild? row30328Orientation.signs box30328_1_gram86_run0 0 0 0 7 (109151191377454) false = box30328_1_gram86_left := by decide +kernel

def box30328_1_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram86_run0 0 0 0 7 (109151191377454) true).map Grid.toRows)
def box30328_1_gram86_right : Option (Grid 12) := box30328_1_gram86_rightRows.map Grid.ofRows
theorem box30328_1_gram86_right_eq : splitChild? row30328Orientation.signs box30328_1_gram86_run0 0 0 0 7 (109151191377454) true = box30328_1_gram86_right := by decide +kernel

theorem box30328_1_gram87_run : box30328_1_gram86_left.bind (run row30328Orientation.signs 0 0x0) = box30328_1_gram86_left :=
  run_from_zero row30328Orientation.signs 0 box30328_1_gram86_left

def box30328_1_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram86_left 0 0 5 7 (-111712545822455) false).map Grid.toRows)
def box30328_1_gram87_left : Option (Grid 12) := box30328_1_gram87_leftRows.map Grid.ofRows
theorem box30328_1_gram87_left_eq : splitChild? row30328Orientation.signs box30328_1_gram86_left 0 0 5 7 (-111712545822455) false = box30328_1_gram87_left := by decide +kernel

def box30328_1_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram86_left 0 0 5 7 (-111712545822455) true).map Grid.toRows)
def box30328_1_gram87_right : Option (Grid 12) := box30328_1_gram87_rightRows.map Grid.ofRows
theorem box30328_1_gram87_right_eq : splitChild? row30328Orientation.signs box30328_1_gram86_left 0 0 5 7 (-111712545822455) true = box30328_1_gram87_right := by decide +kernel

theorem box30328_1_gram88_run : box30328_1_gram87_left.bind (run row30328Orientation.signs 0 0x0) = box30328_1_gram87_left :=
  run_from_zero row30328Orientation.signs 0 box30328_1_gram87_left

def box30328_1_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram87_left 0 0 0 5 (156654255211450) false).map Grid.toRows)
def box30328_1_gram88_left : Option (Grid 12) := box30328_1_gram88_leftRows.map Grid.ofRows
theorem box30328_1_gram88_left_eq : splitChild? row30328Orientation.signs box30328_1_gram87_left 0 0 0 5 (156654255211450) false = box30328_1_gram88_left := by decide +kernel

def box30328_1_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram87_left 0 0 0 5 (156654255211450) true).map Grid.toRows)
def box30328_1_gram88_right : Option (Grid 12) := box30328_1_gram88_rightRows.map Grid.ofRows
theorem box30328_1_gram88_right_eq : splitChild? row30328Orientation.signs box30328_1_gram87_left 0 0 0 5 (156654255211450) true = box30328_1_gram88_right := by decide +kernel

def box30328_1_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram88_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_1_gram89_run0 : Option (Grid 12) := box30328_1_gram89_run0Rows.map Grid.ofRows
theorem box30328_1_gram89_run0_eq : (box30328_1_gram88_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_1_gram89_run0 := by decide +kernel

theorem box30328_1_gram89_run : box30328_1_gram88_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_1_gram89_run0 :=
  box30328_1_gram89_run0_eq

def box30328_1_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram89_run0 0 0 0 7 (61648127543458) false).map Grid.toRows)
def box30328_1_gram89_left : Option (Grid 12) := box30328_1_gram89_leftRows.map Grid.ofRows
theorem box30328_1_gram89_left_eq : splitChild? row30328Orientation.signs box30328_1_gram89_run0 0 0 0 7 (61648127543458) false = box30328_1_gram89_left := by decide +kernel

def box30328_1_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram89_run0 0 0 0 7 (61648127543458) true).map Grid.toRows)
def box30328_1_gram89_right : Option (Grid 12) := box30328_1_gram89_rightRows.map Grid.ofRows
theorem box30328_1_gram89_right_eq : splitChild? row30328Orientation.signs box30328_1_gram89_run0 0 0 0 7 (61648127543458) true = box30328_1_gram89_right := by decide +kernel

theorem box30328_1_gram95_run : box30328_1_gram89_right.bind (run row30328Orientation.signs 0 0x0) = box30328_1_gram89_right :=
  run_from_zero row30328Orientation.signs 0 box30328_1_gram89_right

def box30328_1_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram89_right 0 0 5 7 (-157934932433951) false).map Grid.toRows)
def box30328_1_gram95_left : Option (Grid 12) := box30328_1_gram95_leftRows.map Grid.ofRows
theorem box30328_1_gram95_left_eq : splitChild? row30328Orientation.signs box30328_1_gram89_right 0 0 5 7 (-157934932433951) false = box30328_1_gram95_left := by decide +kernel

def box30328_1_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram89_right 0 0 5 7 (-157934932433951) true).map Grid.toRows)
def box30328_1_gram95_right : Option (Grid 12) := box30328_1_gram95_rightRows.map Grid.ofRows
theorem box30328_1_gram95_right_eq : splitChild? row30328Orientation.signs box30328_1_gram89_right 0 0 5 7 (-157934932433951) true = box30328_1_gram95_right := by decide +kernel

theorem box30328_1_gram126_run : box30328_1_gram88_right.bind (run row30328Orientation.signs 0 0x0) = box30328_1_gram88_right :=
  run_from_zero row30328Orientation.signs 0 box30328_1_gram88_right

def box30328_1_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram88_right 0 0 0 7 (61648127543458) false).map Grid.toRows)
def box30328_1_gram126_left : Option (Grid 12) := box30328_1_gram126_leftRows.map Grid.ofRows
theorem box30328_1_gram126_left_eq : splitChild? row30328Orientation.signs box30328_1_gram88_right 0 0 0 7 (61648127543458) false = box30328_1_gram126_left := by decide +kernel

def box30328_1_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram88_right 0 0 0 7 (61648127543458) true).map Grid.toRows)
def box30328_1_gram126_right : Option (Grid 12) := box30328_1_gram126_rightRows.map Grid.ofRows
theorem box30328_1_gram126_right_eq : splitChild? row30328Orientation.signs box30328_1_gram88_right 0 0 0 7 (61648127543458) true = box30328_1_gram126_right := by decide +kernel

def box30328_1_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram126_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_1_gram142_run0 : Option (Grid 12) := box30328_1_gram142_run0Rows.map Grid.ofRows
theorem box30328_1_gram142_run0_eq : (box30328_1_gram126_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_1_gram142_run0 := by decide +kernel

theorem box30328_1_gram142_run : box30328_1_gram126_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_1_gram142_run0 :=
  box30328_1_gram142_run0_eq

def box30328_1_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram142_run0 0 0 5 7 (-157934932433951) false).map Grid.toRows)
def box30328_1_gram142_left : Option (Grid 12) := box30328_1_gram142_leftRows.map Grid.ofRows
theorem box30328_1_gram142_left_eq : splitChild? row30328Orientation.signs box30328_1_gram142_run0 0 0 5 7 (-157934932433951) false = box30328_1_gram142_left := by decide +kernel

def box30328_1_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram142_run0 0 0 5 7 (-157934932433951) true).map Grid.toRows)
def box30328_1_gram142_right : Option (Grid 12) := box30328_1_gram142_rightRows.map Grid.ofRows
theorem box30328_1_gram142_right_eq : splitChild? row30328Orientation.signs box30328_1_gram142_run0 0 0 5 7 (-157934932433951) true = box30328_1_gram142_right := by decide +kernel

theorem box30328_1_gram158_run : box30328_1_gram142_right.bind (run row30328Orientation.signs 0 0x0) = box30328_1_gram142_right :=
  run_from_zero row30328Orientation.signs 0 box30328_1_gram142_right

def box30328_1_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram142_right 0 0 0 5 (180405787128448) false).map Grid.toRows)
def box30328_1_gram158_left : Option (Grid 12) := box30328_1_gram158_leftRows.map Grid.ofRows
theorem box30328_1_gram158_left_eq : splitChild? row30328Orientation.signs box30328_1_gram142_right 0 0 0 5 (180405787128448) false = box30328_1_gram158_left := by decide +kernel

def box30328_1_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram142_right 0 0 0 5 (180405787128448) true).map Grid.toRows)
def box30328_1_gram158_right : Option (Grid 12) := box30328_1_gram158_rightRows.map Grid.ofRows
theorem box30328_1_gram158_right_eq : splitChild? row30328Orientation.signs box30328_1_gram142_right 0 0 0 5 (180405787128448) true = box30328_1_gram158_right := by decide +kernel

def box30328_1_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram86_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
def box30328_1_gram194_run0 : Option (Grid 12) := box30328_1_gram194_run0Rows.map Grid.ofRows
theorem box30328_1_gram194_run0_eq : (box30328_1_gram86_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_1_gram194_run0 := by decide +kernel

theorem box30328_1_gram194_run : box30328_1_gram86_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_1_gram194_run0 :=
  box30328_1_gram194_run0_eq

def box30328_1_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram194_run0 0 0 5 7 (-111712545822455) false).map Grid.toRows)
def box30328_1_gram194_left : Option (Grid 12) := box30328_1_gram194_leftRows.map Grid.ofRows
theorem box30328_1_gram194_left_eq : splitChild? row30328Orientation.signs box30328_1_gram194_run0 0 0 5 7 (-111712545822455) false = box30328_1_gram194_left := by decide +kernel

def box30328_1_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram194_run0 0 0 5 7 (-111712545822455) true).map Grid.toRows)
def box30328_1_gram194_right : Option (Grid 12) := box30328_1_gram194_rightRows.map Grid.ofRows
theorem box30328_1_gram194_right_eq : splitChild? row30328Orientation.signs box30328_1_gram194_run0 0 0 5 7 (-111712545822455) true = box30328_1_gram194_right := by decide +kernel

theorem box30328_1_gram195_run : box30328_1_gram194_left.bind (run row30328Orientation.signs 0 0x0) = box30328_1_gram194_left :=
  run_from_zero row30328Orientation.signs 0 box30328_1_gram194_left

def box30328_1_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram194_left 0 0 0 5 (156654255211450) false).map Grid.toRows)
def box30328_1_gram195_left : Option (Grid 12) := box30328_1_gram195_leftRows.map Grid.ofRows
theorem box30328_1_gram195_left_eq : splitChild? row30328Orientation.signs box30328_1_gram194_left 0 0 0 5 (156654255211450) false = box30328_1_gram195_left := by decide +kernel

def box30328_1_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram194_left 0 0 0 5 (156654255211450) true).map Grid.toRows)
def box30328_1_gram195_right : Option (Grid 12) := box30328_1_gram195_rightRows.map Grid.ofRows
theorem box30328_1_gram195_right_eq : splitChild? row30328Orientation.signs box30328_1_gram194_left 0 0 0 5 (156654255211450) true = box30328_1_gram195_right := by decide +kernel

theorem box30328_1_gram196_run : box30328_1_gram195_left.bind (run row30328Orientation.signs 0 0x0) = box30328_1_gram195_left :=
  run_from_zero row30328Orientation.signs 0 box30328_1_gram195_left

def box30328_1_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram195_left 0 0 0 7 (156654255211450) false).map Grid.toRows)
def box30328_1_gram196_left : Option (Grid 12) := box30328_1_gram196_leftRows.map Grid.ofRows
theorem box30328_1_gram196_left_eq : splitChild? row30328Orientation.signs box30328_1_gram195_left 0 0 0 7 (156654255211450) false = box30328_1_gram196_left := by decide +kernel

def box30328_1_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram195_left 0 0 0 7 (156654255211450) true).map Grid.toRows)
def box30328_1_gram196_right : Option (Grid 12) := box30328_1_gram196_rightRows.map Grid.ofRows
theorem box30328_1_gram196_right_eq : splitChild? row30328Orientation.signs box30328_1_gram195_left 0 0 0 7 (156654255211450) true = box30328_1_gram196_right := by decide +kernel

def box30328_1_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram196_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_1_gram197_run0 : Option (Grid 12) := box30328_1_gram197_run0Rows.map Grid.ofRows
theorem box30328_1_gram197_run0_eq : (box30328_1_gram196_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_1_gram197_run0 := by decide +kernel

theorem box30328_1_gram197_run : box30328_1_gram196_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_1_gram197_run0 :=
  box30328_1_gram197_run0_eq

def box30328_1_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram197_run0 0 0 5 7 (-157934932433951) false).map Grid.toRows)
def box30328_1_gram197_left : Option (Grid 12) := box30328_1_gram197_leftRows.map Grid.ofRows
theorem box30328_1_gram197_left_eq : splitChild? row30328Orientation.signs box30328_1_gram197_run0 0 0 5 7 (-157934932433951) false = box30328_1_gram197_left := by decide +kernel

def box30328_1_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram197_run0 0 0 5 7 (-157934932433951) true).map Grid.toRows)
def box30328_1_gram197_right : Option (Grid 12) := box30328_1_gram197_rightRows.map Grid.ofRows
theorem box30328_1_gram197_right_eq : splitChild? row30328Orientation.signs box30328_1_gram197_run0 0 0 5 7 (-157934932433951) true = box30328_1_gram197_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
