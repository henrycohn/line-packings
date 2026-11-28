module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (205635062673177, 205819780626643)))).map Grid.toRows)
def box27686_10_start : Option (Grid 12) := box27686_10_startRows.map Grid.ofRows
theorem box27686_10_start_eq : (some (angleStart row27686Pattern row27686Cuts (205635062673177, 205819780626643))) = box27686_10_start := by decide +kernel

def box27686_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_start.bind (run row27686Orientation.signs 6 0x321021303210647243909140))).map Grid.toRows)
def box27686_10_gram0_run0 : Option (Grid 12) := box27686_10_gram0_run0Rows.map Grid.ofRows
theorem box27686_10_gram0_run0_eq : (box27686_10_start.bind (run row27686Orientation.signs 6 0x321021303210647243909140)) = box27686_10_gram0_run0 := by decide +kernel

theorem box27686_10_gram0_run : box27686_10_start.bind (run row27686Orientation.signs 6 0x321021303210647243909140) = box27686_10_gram0_run0 :=
  box27686_10_gram0_run0_eq

def box27686_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram0_run0 0 0 3 7 (13472949736186) false).map Grid.toRows)
def box27686_10_gram0_left : Option (Grid 12) := box27686_10_gram0_leftRows.map Grid.ofRows
theorem box27686_10_gram0_left_eq : splitChild? row27686Orientation.signs box27686_10_gram0_run0 0 0 3 7 (13472949736186) false = box27686_10_gram0_left := by decide +kernel

def box27686_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram0_run0 0 0 3 7 (13472949736186) true).map Grid.toRows)
def box27686_10_gram0_right : Option (Grid 12) := box27686_10_gram0_rightRows.map Grid.ofRows
theorem box27686_10_gram0_right_eq : splitChild? row27686Orientation.signs box27686_10_gram0_run0 0 0 3 7 (13472949736186) true = box27686_10_gram0_right := by decide +kernel

theorem box27686_10_gram1_run : box27686_10_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram0_left

def box27686_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram0_left 0 0 3 7 (-82700465709042) false).map Grid.toRows)
def box27686_10_gram1_left : Option (Grid 12) := box27686_10_gram1_leftRows.map Grid.ofRows
theorem box27686_10_gram1_left_eq : splitChild? row27686Orientation.signs box27686_10_gram0_left 0 0 3 7 (-82700465709042) false = box27686_10_gram1_left := by decide +kernel

def box27686_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram0_left 0 0 3 7 (-82700465709042) true).map Grid.toRows)
def box27686_10_gram1_right : Option (Grid 12) := box27686_10_gram1_rightRows.map Grid.ofRows
theorem box27686_10_gram1_right_eq : splitChild? row27686Orientation.signs box27686_10_gram0_left 0 0 3 7 (-82700465709042) true = box27686_10_gram1_right := by decide +kernel

theorem box27686_10_gram21_run : box27686_10_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram1_right

def box27686_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1_right 0 0 1 7 (-112401667432165) false).map Grid.toRows)
def box27686_10_gram21_left : Option (Grid 12) := box27686_10_gram21_leftRows.map Grid.ofRows
theorem box27686_10_gram21_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1_right 0 0 1 7 (-112401667432165) false = box27686_10_gram21_left := by decide +kernel

def box27686_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1_right 0 0 1 7 (-112401667432165) true).map Grid.toRows)
def box27686_10_gram21_right : Option (Grid 12) := box27686_10_gram21_rightRows.map Grid.ofRows
theorem box27686_10_gram21_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1_right 0 0 1 7 (-112401667432165) true = box27686_10_gram21_right := by decide +kernel

def box27686_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram21_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
def box27686_10_gram22_run0 : Option (Grid 12) := box27686_10_gram22_run0Rows.map Grid.ofRows
theorem box27686_10_gram22_run0_eq : (box27686_10_gram21_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_10_gram22_run0 := by decide +kernel

theorem box27686_10_gram22_run : box27686_10_gram21_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_10_gram22_run0 :=
  box27686_10_gram22_run0_eq

def box27686_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram22_run0 0 0 1 10 (112401667432164) false).map Grid.toRows)
def box27686_10_gram22_left : Option (Grid 12) := box27686_10_gram22_leftRows.map Grid.ofRows
theorem box27686_10_gram22_left_eq : splitChild? row27686Orientation.signs box27686_10_gram22_run0 0 0 1 10 (112401667432164) false = box27686_10_gram22_left := by decide +kernel

def box27686_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram22_run0 0 0 1 10 (112401667432164) true).map Grid.toRows)
def box27686_10_gram22_right : Option (Grid 12) := box27686_10_gram22_rightRows.map Grid.ofRows
theorem box27686_10_gram22_right_eq : splitChild? row27686Orientation.signs box27686_10_gram22_run0 0 0 1 10 (112401667432164) true = box27686_10_gram22_right := by decide +kernel

theorem box27686_10_gram88_run : box27686_10_gram22_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram22_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram22_right

def box27686_10_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram22_right 0 0 3 7 (-34613757986428) false).map Grid.toRows)
def box27686_10_gram88_left : Option (Grid 12) := box27686_10_gram88_leftRows.map Grid.ofRows
theorem box27686_10_gram88_left_eq : splitChild? row27686Orientation.signs box27686_10_gram22_right 0 0 3 7 (-34613757986428) false = box27686_10_gram88_left := by decide +kernel

def box27686_10_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram22_right 0 0 3 7 (-34613757986428) true).map Grid.toRows)
def box27686_10_gram88_right : Option (Grid 12) := box27686_10_gram88_rightRows.map Grid.ofRows
theorem box27686_10_gram88_right_eq : splitChild? row27686Orientation.signs box27686_10_gram22_right 0 0 3 7 (-34613757986428) true = box27686_10_gram88_right := by decide +kernel

theorem box27686_10_gram114_run : box27686_10_gram88_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram88_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram88_right

def box27686_10_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram88_right 0 0 1 10 (159110724029403) false).map Grid.toRows)
def box27686_10_gram114_left : Option (Grid 12) := box27686_10_gram114_leftRows.map Grid.ofRows
theorem box27686_10_gram114_left_eq : splitChild? row27686Orientation.signs box27686_10_gram88_right 0 0 1 10 (159110724029403) false = box27686_10_gram114_left := by decide +kernel

def box27686_10_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram88_right 0 0 1 10 (159110724029403) true).map Grid.toRows)
def box27686_10_gram114_right : Option (Grid 12) := box27686_10_gram114_rightRows.map Grid.ofRows
theorem box27686_10_gram114_right_eq : splitChild? row27686Orientation.signs box27686_10_gram88_right 0 0 1 10 (159110724029403) true = box27686_10_gram114_right := by decide +kernel

theorem box27686_10_gram115_run : box27686_10_gram114_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram114_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram114_left

def box27686_10_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram114_left 0 0 1 7 (-159110724029404) false).map Grid.toRows)
def box27686_10_gram115_left : Option (Grid 12) := box27686_10_gram115_leftRows.map Grid.ofRows
theorem box27686_10_gram115_left_eq : splitChild? row27686Orientation.signs box27686_10_gram114_left 0 0 1 7 (-159110724029404) false = box27686_10_gram115_left := by decide +kernel

def box27686_10_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram114_left 0 0 1 7 (-159110724029404) true).map Grid.toRows)
def box27686_10_gram115_right : Option (Grid 12) := box27686_10_gram115_rightRows.map Grid.ofRows
theorem box27686_10_gram115_right_eq : splitChild? row27686Orientation.signs box27686_10_gram114_left 0 0 1 7 (-159110724029404) true = box27686_10_gram115_right := by decide +kernel

def box27686_10_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram115_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
def box27686_10_gram125_run0 : Option (Grid 12) := box27686_10_gram125_run0Rows.map Grid.ofRows
theorem box27686_10_gram125_run0_eq : (box27686_10_gram115_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_10_gram125_run0 := by decide +kernel

theorem box27686_10_gram125_run : box27686_10_gram115_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_10_gram125_run0 :=
  box27686_10_gram125_run0_eq

def box27686_10_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram125_run0 0 0 3 7 (-10570404125121) false).map Grid.toRows)
def box27686_10_gram125_left : Option (Grid 12) := box27686_10_gram125_leftRows.map Grid.ofRows
theorem box27686_10_gram125_left_eq : splitChild? row27686Orientation.signs box27686_10_gram125_run0 0 0 3 7 (-10570404125121) false = box27686_10_gram125_left := by decide +kernel

def box27686_10_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram125_run0 0 0 3 7 (-10570404125121) true).map Grid.toRows)
def box27686_10_gram125_right : Option (Grid 12) := box27686_10_gram125_rightRows.map Grid.ofRows
theorem box27686_10_gram125_right_eq : splitChild? row27686Orientation.signs box27686_10_gram125_run0 0 0 3 7 (-10570404125121) true = box27686_10_gram125_right := by decide +kernel

theorem box27686_10_gram195_run : box27686_10_gram21_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram21_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram21_right

def box27686_10_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram21_right 0 0 1 10 (112401667432164) false).map Grid.toRows)
def box27686_10_gram195_left : Option (Grid 12) := box27686_10_gram195_leftRows.map Grid.ofRows
theorem box27686_10_gram195_left_eq : splitChild? row27686Orientation.signs box27686_10_gram21_right 0 0 1 10 (112401667432164) false = box27686_10_gram195_left := by decide +kernel

def box27686_10_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram21_right 0 0 1 10 (112401667432164) true).map Grid.toRows)
def box27686_10_gram195_right : Option (Grid 12) := box27686_10_gram195_rightRows.map Grid.ofRows
theorem box27686_10_gram195_right_eq : splitChild? row27686Orientation.signs box27686_10_gram21_right 0 0 1 10 (112401667432164) true = box27686_10_gram195_right := by decide +kernel

theorem box27686_10_gram196_run : box27686_10_gram195_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram195_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram195_left

def box27686_10_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram195_left 0 0 3 7 (-34613757986428) false).map Grid.toRows)
def box27686_10_gram196_left : Option (Grid 12) := box27686_10_gram196_leftRows.map Grid.ofRows
theorem box27686_10_gram196_left_eq : splitChild? row27686Orientation.signs box27686_10_gram195_left 0 0 3 7 (-34613757986428) false = box27686_10_gram196_left := by decide +kernel

def box27686_10_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram195_left 0 0 3 7 (-34613757986428) true).map Grid.toRows)
def box27686_10_gram196_right : Option (Grid 12) := box27686_10_gram196_rightRows.map Grid.ofRows
theorem box27686_10_gram196_right_eq : splitChild? row27686Orientation.signs box27686_10_gram195_left 0 0 3 7 (-34613757986428) true = box27686_10_gram196_right := by decide +kernel

def box27686_10_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram196_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_10_gram220_run0 : Option (Grid 12) := box27686_10_gram220_run0Rows.map Grid.ofRows
theorem box27686_10_gram220_run0_eq : (box27686_10_gram196_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_10_gram220_run0 := by decide +kernel

theorem box27686_10_gram220_run : box27686_10_gram196_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_10_gram220_run0 :=
  box27686_10_gram220_run0_eq

def box27686_10_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram220_run0 0 0 1 7 (-65692610834926) false).map Grid.toRows)
def box27686_10_gram220_left : Option (Grid 12) := box27686_10_gram220_leftRows.map Grid.ofRows
theorem box27686_10_gram220_left_eq : splitChild? row27686Orientation.signs box27686_10_gram220_run0 0 0 1 7 (-65692610834926) false = box27686_10_gram220_left := by decide +kernel

def box27686_10_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram220_run0 0 0 1 7 (-65692610834926) true).map Grid.toRows)
def box27686_10_gram220_right : Option (Grid 12) := box27686_10_gram220_rightRows.map Grid.ofRows
theorem box27686_10_gram220_right_eq : splitChild? row27686Orientation.signs box27686_10_gram220_run0 0 0 1 7 (-65692610834926) true = box27686_10_gram220_right := by decide +kernel

theorem box27686_10_gram259_run : box27686_10_gram195_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram195_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram195_right

def box27686_10_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram195_right 0 0 3 7 (-34613757986428) false).map Grid.toRows)
def box27686_10_gram259_left : Option (Grid 12) := box27686_10_gram259_leftRows.map Grid.ofRows
theorem box27686_10_gram259_left_eq : splitChild? row27686Orientation.signs box27686_10_gram195_right 0 0 3 7 (-34613757986428) false = box27686_10_gram259_left := by decide +kernel

def box27686_10_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram195_right 0 0 3 7 (-34613757986428) true).map Grid.toRows)
def box27686_10_gram259_right : Option (Grid 12) := box27686_10_gram259_rightRows.map Grid.ofRows
theorem box27686_10_gram259_right_eq : splitChild? row27686Orientation.signs box27686_10_gram195_right 0 0 3 7 (-34613757986428) true = box27686_10_gram259_right := by decide +kernel

def box27686_10_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram259_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_10_gram267_run0 : Option (Grid 12) := box27686_10_gram267_run0Rows.map Grid.ofRows
theorem box27686_10_gram267_run0_eq : (box27686_10_gram259_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_10_gram267_run0 := by decide +kernel

theorem box27686_10_gram267_run : box27686_10_gram259_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_10_gram267_run0 :=
  box27686_10_gram267_run0_eq

def box27686_10_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram267_run0 0 0 1 7 (-65692610834926) false).map Grid.toRows)
def box27686_10_gram267_left : Option (Grid 12) := box27686_10_gram267_leftRows.map Grid.ofRows
theorem box27686_10_gram267_left_eq : splitChild? row27686Orientation.signs box27686_10_gram267_run0 0 0 1 7 (-65692610834926) false = box27686_10_gram267_left := by decide +kernel

def box27686_10_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram267_run0 0 0 1 7 (-65692610834926) true).map Grid.toRows)
def box27686_10_gram267_right : Option (Grid 12) := box27686_10_gram267_rightRows.map Grid.ofRows
theorem box27686_10_gram267_right_eq : splitChild? row27686Orientation.signs box27686_10_gram267_run0 0 0 1 7 (-65692610834926) true = box27686_10_gram267_right := by decide +kernel

theorem box27686_10_gram268_run : box27686_10_gram267_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram267_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram267_left

def box27686_10_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram267_left 0 0 1 10 (159110724029403) false).map Grid.toRows)
def box27686_10_gram268_left : Option (Grid 12) := box27686_10_gram268_leftRows.map Grid.ofRows
theorem box27686_10_gram268_left_eq : splitChild? row27686Orientation.signs box27686_10_gram267_left 0 0 1 10 (159110724029403) false = box27686_10_gram268_left := by decide +kernel

def box27686_10_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram267_left 0 0 1 10 (159110724029403) true).map Grid.toRows)
def box27686_10_gram268_right : Option (Grid 12) := box27686_10_gram268_rightRows.map Grid.ofRows
theorem box27686_10_gram268_right_eq : splitChild? row27686Orientation.signs box27686_10_gram267_left 0 0 1 10 (159110724029403) true = box27686_10_gram268_right := by decide +kernel

def box27686_10_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram268_left.bind (run row27686Orientation.signs 3 0x4375547175a1))).map Grid.toRows)
def box27686_10_gram269_run0 : Option (Grid 12) := box27686_10_gram269_run0Rows.map Grid.ofRows
theorem box27686_10_gram269_run0_eq : (box27686_10_gram268_left.bind (run row27686Orientation.signs 3 0x4375547175a1)) = box27686_10_gram269_run0 := by decide +kernel

theorem box27686_10_gram269_run : box27686_10_gram268_left.bind (run row27686Orientation.signs 3 0x4375547175a1) = box27686_10_gram269_run0 :=
  box27686_10_gram269_run0_eq

def box27686_10_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram269_run0 0 0 3 7 (-10570404125121) false).map Grid.toRows)
def box27686_10_gram269_left : Option (Grid 12) := box27686_10_gram269_leftRows.map Grid.ofRows
theorem box27686_10_gram269_left_eq : splitChild? row27686Orientation.signs box27686_10_gram269_run0 0 0 3 7 (-10570404125121) false = box27686_10_gram269_left := by decide +kernel

def box27686_10_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram269_run0 0 0 3 7 (-10570404125121) true).map Grid.toRows)
def box27686_10_gram269_right : Option (Grid 12) := box27686_10_gram269_rightRows.map Grid.ofRows
theorem box27686_10_gram269_right_eq : splitChild? row27686Orientation.signs box27686_10_gram269_run0 0 0 3 7 (-10570404125121) true = box27686_10_gram269_right := by decide +kernel

theorem box27686_10_gram307_run : box27686_10_gram269_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram269_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram269_right

def box27686_10_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram269_right 0 0 1 7 (-89047139133546) false).map Grid.toRows)
def box27686_10_gram307_left : Option (Grid 12) := box27686_10_gram307_leftRows.map Grid.ofRows
theorem box27686_10_gram307_left_eq : splitChild? row27686Orientation.signs box27686_10_gram269_right 0 0 1 7 (-89047139133546) false = box27686_10_gram307_left := by decide +kernel

def box27686_10_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram269_right 0 0 1 7 (-89047139133546) true).map Grid.toRows)
def box27686_10_gram307_right : Option (Grid 12) := box27686_10_gram307_rightRows.map Grid.ofRows
theorem box27686_10_gram307_right_eq : splitChild? row27686Orientation.signs box27686_10_gram269_right 0 0 1 7 (-89047139133546) true = box27686_10_gram307_right := by decide +kernel

def box27686_10_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram307_right.bind (run row27686Orientation.signs 7 0x9541327043a7a4715471a3717031))).map Grid.toRows)
def box27686_10_gram333_run0 : Option (Grid 12) := box27686_10_gram333_run0Rows.map Grid.ofRows
theorem box27686_10_gram333_run0_eq : (box27686_10_gram307_right.bind (run row27686Orientation.signs 7 0x9541327043a7a4715471a3717031)) = box27686_10_gram333_run0 := by decide +kernel

theorem box27686_10_gram333_run : box27686_10_gram307_right.bind (run row27686Orientation.signs 7 0x9541327043a7a4715471a3717031) = box27686_10_gram333_run0 :=
  box27686_10_gram333_run0_eq

def box27686_10_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram333_run0 0 0 1 10 (135756195730783) false).map Grid.toRows)
def box27686_10_gram333_left : Option (Grid 12) := box27686_10_gram333_leftRows.map Grid.ofRows
theorem box27686_10_gram333_left_eq : splitChild? row27686Orientation.signs box27686_10_gram333_run0 0 0 1 10 (135756195730783) false = box27686_10_gram333_left := by decide +kernel

def box27686_10_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram333_run0 0 0 1 10 (135756195730783) true).map Grid.toRows)
def box27686_10_gram333_right : Option (Grid 12) := box27686_10_gram333_rightRows.map Grid.ofRows
theorem box27686_10_gram333_right_eq : splitChild? row27686Orientation.signs box27686_10_gram333_run0 0 0 1 10 (135756195730783) true = box27686_10_gram333_right := by decide +kernel

theorem box27686_10_gram392_run : box27686_10_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram0_right

def box27686_10_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram0_right 0 0 3 7 (109646365181414) false).map Grid.toRows)
def box27686_10_gram392_left : Option (Grid 12) := box27686_10_gram392_leftRows.map Grid.ofRows
theorem box27686_10_gram392_left_eq : splitChild? row27686Orientation.signs box27686_10_gram0_right 0 0 3 7 (109646365181414) false = box27686_10_gram392_left := by decide +kernel

def box27686_10_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram0_right 0 0 3 7 (109646365181414) true).map Grid.toRows)
def box27686_10_gram392_right : Option (Grid 12) := box27686_10_gram392_rightRows.map Grid.ofRows
theorem box27686_10_gram392_right_eq : splitChild? row27686Orientation.signs box27686_10_gram0_right 0 0 3 7 (109646365181414) true = box27686_10_gram392_right := by decide +kernel

theorem box27686_10_gram393_run : box27686_10_gram392_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram392_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram392_left

def box27686_10_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram392_left 0 0 1 7 (-112401667432165) false).map Grid.toRows)
def box27686_10_gram393_left : Option (Grid 12) := box27686_10_gram393_leftRows.map Grid.ofRows
theorem box27686_10_gram393_left_eq : splitChild? row27686Orientation.signs box27686_10_gram392_left 0 0 1 7 (-112401667432165) false = box27686_10_gram393_left := by decide +kernel

def box27686_10_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram392_left 0 0 1 7 (-112401667432165) true).map Grid.toRows)
def box27686_10_gram393_right : Option (Grid 12) := box27686_10_gram393_rightRows.map Grid.ofRows
theorem box27686_10_gram393_right_eq : splitChild? row27686Orientation.signs box27686_10_gram392_left 0 0 1 7 (-112401667432165) true = box27686_10_gram393_right := by decide +kernel

def box27686_10_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram393_left.bind (run row27686Orientation.signs 2 0x91747531))).map Grid.toRows)
def box27686_10_gram394_run0 : Option (Grid 12) := box27686_10_gram394_run0Rows.map Grid.ofRows
theorem box27686_10_gram394_run0_eq : (box27686_10_gram393_left.bind (run row27686Orientation.signs 2 0x91747531)) = box27686_10_gram394_run0 := by decide +kernel

theorem box27686_10_gram394_run : box27686_10_gram393_left.bind (run row27686Orientation.signs 2 0x91747531) = box27686_10_gram394_run0 :=
  box27686_10_gram394_run0_eq

def box27686_10_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram394_run0 0 0 1 10 (112401667432164) false).map Grid.toRows)
def box27686_10_gram394_left : Option (Grid 12) := box27686_10_gram394_leftRows.map Grid.ofRows
theorem box27686_10_gram394_left_eq : splitChild? row27686Orientation.signs box27686_10_gram394_run0 0 0 1 10 (112401667432164) false = box27686_10_gram394_left := by decide +kernel

def box27686_10_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram394_run0 0 0 1 10 (112401667432164) true).map Grid.toRows)
def box27686_10_gram394_right : Option (Grid 12) := box27686_10_gram394_rightRows.map Grid.ofRows
theorem box27686_10_gram394_right_eq : splitChild? row27686Orientation.signs box27686_10_gram394_run0 0 0 1 10 (112401667432164) true = box27686_10_gram394_right := by decide +kernel

theorem box27686_10_gram477_run : box27686_10_gram393_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram393_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram393_right

def box27686_10_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram393_right 0 0 1 10 (112401667432164) false).map Grid.toRows)
def box27686_10_gram477_left : Option (Grid 12) := box27686_10_gram477_leftRows.map Grid.ofRows
theorem box27686_10_gram477_left_eq : splitChild? row27686Orientation.signs box27686_10_gram393_right 0 0 1 10 (112401667432164) false = box27686_10_gram477_left := by decide +kernel

def box27686_10_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram393_right 0 0 1 10 (112401667432164) true).map Grid.toRows)
def box27686_10_gram477_right : Option (Grid 12) := box27686_10_gram477_rightRows.map Grid.ofRows
theorem box27686_10_gram477_right_eq : splitChild? row27686Orientation.signs box27686_10_gram393_right 0 0 1 10 (112401667432164) true = box27686_10_gram477_right := by decide +kernel

theorem box27686_10_gram478_run : box27686_10_gram477_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram477_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram477_left

def box27686_10_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram477_left 0 0 3 7 (61559657458800) false).map Grid.toRows)
def box27686_10_gram478_left : Option (Grid 12) := box27686_10_gram478_leftRows.map Grid.ofRows
theorem box27686_10_gram478_left_eq : splitChild? row27686Orientation.signs box27686_10_gram477_left 0 0 3 7 (61559657458800) false = box27686_10_gram478_left := by decide +kernel

def box27686_10_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram477_left 0 0 3 7 (61559657458800) true).map Grid.toRows)
def box27686_10_gram478_right : Option (Grid 12) := box27686_10_gram478_rightRows.map Grid.ofRows
theorem box27686_10_gram478_right_eq : splitChild? row27686Orientation.signs box27686_10_gram477_left 0 0 3 7 (61559657458800) true = box27686_10_gram478_right := by decide +kernel

theorem box27686_10_gram479_run : box27686_10_gram478_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram478_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram478_left

def box27686_10_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram478_left 0 0 1 7 (-65692610834926) false).map Grid.toRows)
def box27686_10_gram479_left : Option (Grid 12) := box27686_10_gram479_leftRows.map Grid.ofRows
theorem box27686_10_gram479_left_eq : splitChild? row27686Orientation.signs box27686_10_gram478_left 0 0 1 7 (-65692610834926) false = box27686_10_gram479_left := by decide +kernel

def box27686_10_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram478_left 0 0 1 7 (-65692610834926) true).map Grid.toRows)
def box27686_10_gram479_right : Option (Grid 12) := box27686_10_gram479_rightRows.map Grid.ofRows
theorem box27686_10_gram479_right_eq : splitChild? row27686Orientation.signs box27686_10_gram478_left 0 0 1 7 (-65692610834926) true = box27686_10_gram479_right := by decide +kernel

theorem box27686_10_gram515_run : box27686_10_gram479_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram479_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram479_right

def box27686_10_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram479_right 0 0 1 10 (65692610834925) false).map Grid.toRows)
def box27686_10_gram515_left : Option (Grid 12) := box27686_10_gram515_leftRows.map Grid.ofRows
theorem box27686_10_gram515_left_eq : splitChild? row27686Orientation.signs box27686_10_gram479_right 0 0 1 10 (65692610834925) false = box27686_10_gram515_left := by decide +kernel

def box27686_10_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram479_right 0 0 1 10 (65692610834925) true).map Grid.toRows)
def box27686_10_gram515_right : Option (Grid 12) := box27686_10_gram515_rightRows.map Grid.ofRows
theorem box27686_10_gram515_right_eq : splitChild? row27686Orientation.signs box27686_10_gram479_right 0 0 1 10 (65692610834925) true = box27686_10_gram515_right := by decide +kernel

theorem box27686_10_gram529_run : box27686_10_gram515_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram515_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram515_right

def box27686_10_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram515_right 0 0 3 7 (37516303597493) false).map Grid.toRows)
def box27686_10_gram529_left : Option (Grid 12) := box27686_10_gram529_leftRows.map Grid.ofRows
theorem box27686_10_gram529_left_eq : splitChild? row27686Orientation.signs box27686_10_gram515_right 0 0 3 7 (37516303597493) false = box27686_10_gram529_left := by decide +kernel

def box27686_10_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram515_right 0 0 3 7 (37516303597493) true).map Grid.toRows)
def box27686_10_gram529_right : Option (Grid 12) := box27686_10_gram529_rightRows.map Grid.ofRows
theorem box27686_10_gram529_right_eq : splitChild? row27686Orientation.signs box27686_10_gram515_right 0 0 3 7 (37516303597493) true = box27686_10_gram529_right := by decide +kernel

theorem box27686_10_gram558_run : box27686_10_gram478_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram478_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram478_right

def box27686_10_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram478_right 0 0 1 7 (-65692610834926) false).map Grid.toRows)
def box27686_10_gram558_left : Option (Grid 12) := box27686_10_gram558_leftRows.map Grid.ofRows
theorem box27686_10_gram558_left_eq : splitChild? row27686Orientation.signs box27686_10_gram478_right 0 0 1 7 (-65692610834926) false = box27686_10_gram558_left := by decide +kernel

def box27686_10_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram478_right 0 0 1 7 (-65692610834926) true).map Grid.toRows)
def box27686_10_gram558_right : Option (Grid 12) := box27686_10_gram558_rightRows.map Grid.ofRows
theorem box27686_10_gram558_right_eq : splitChild? row27686Orientation.signs box27686_10_gram478_right 0 0 1 7 (-65692610834926) true = box27686_10_gram558_right := by decide +kernel

theorem box27686_10_gram604_run : box27686_10_gram558_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram558_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram558_right

def box27686_10_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram558_right 0 0 1 10 (65692610834925) false).map Grid.toRows)
def box27686_10_gram604_left : Option (Grid 12) := box27686_10_gram604_leftRows.map Grid.ofRows
theorem box27686_10_gram604_left_eq : splitChild? row27686Orientation.signs box27686_10_gram558_right 0 0 1 10 (65692610834925) false = box27686_10_gram604_left := by decide +kernel

def box27686_10_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram558_right 0 0 1 10 (65692610834925) true).map Grid.toRows)
def box27686_10_gram604_right : Option (Grid 12) := box27686_10_gram604_rightRows.map Grid.ofRows
theorem box27686_10_gram604_right_eq : splitChild? row27686Orientation.signs box27686_10_gram558_right 0 0 1 10 (65692610834925) true = box27686_10_gram604_right := by decide +kernel

def box27686_10_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram604_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
def box27686_10_gram605_run0 : Option (Grid 12) := box27686_10_gram605_run0Rows.map Grid.ofRows
theorem box27686_10_gram605_run0_eq : (box27686_10_gram604_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_10_gram605_run0 := by decide +kernel

theorem box27686_10_gram605_run : box27686_10_gram604_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_10_gram605_run0 :=
  box27686_10_gram605_run0_eq

def box27686_10_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram605_run0 0 0 3 7 (85603011320107) false).map Grid.toRows)
def box27686_10_gram605_left : Option (Grid 12) := box27686_10_gram605_leftRows.map Grid.ofRows
theorem box27686_10_gram605_left_eq : splitChild? row27686Orientation.signs box27686_10_gram605_run0 0 0 3 7 (85603011320107) false = box27686_10_gram605_left := by decide +kernel

def box27686_10_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram605_run0 0 0 3 7 (85603011320107) true).map Grid.toRows)
def box27686_10_gram605_right : Option (Grid 12) := box27686_10_gram605_rightRows.map Grid.ofRows
theorem box27686_10_gram605_right_eq : splitChild? row27686Orientation.signs box27686_10_gram605_run0 0 0 3 7 (85603011320107) true = box27686_10_gram605_right := by decide +kernel

theorem box27686_10_gram648_run : box27686_10_gram604_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram604_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram604_right

def box27686_10_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram604_right 0 0 3 7 (85603011320107) false).map Grid.toRows)
def box27686_10_gram648_left : Option (Grid 12) := box27686_10_gram648_leftRows.map Grid.ofRows
theorem box27686_10_gram648_left_eq : splitChild? row27686Orientation.signs box27686_10_gram604_right 0 0 3 7 (85603011320107) false = box27686_10_gram648_left := by decide +kernel

def box27686_10_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram604_right 0 0 3 7 (85603011320107) true).map Grid.toRows)
def box27686_10_gram648_right : Option (Grid 12) := box27686_10_gram648_rightRows.map Grid.ofRows
theorem box27686_10_gram648_right_eq : splitChild? row27686Orientation.signs box27686_10_gram604_right 0 0 3 7 (85603011320107) true = box27686_10_gram648_right := by decide +kernel

theorem box27686_10_gram649_run : box27686_10_gram648_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram648_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram648_left

def box27686_10_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram648_left 0 0 1 7 (-42338082536306) false).map Grid.toRows)
def box27686_10_gram649_left : Option (Grid 12) := box27686_10_gram649_leftRows.map Grid.ofRows
theorem box27686_10_gram649_left_eq : splitChild? row27686Orientation.signs box27686_10_gram648_left 0 0 1 7 (-42338082536306) false = box27686_10_gram649_left := by decide +kernel

def box27686_10_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram648_left 0 0 1 7 (-42338082536306) true).map Grid.toRows)
def box27686_10_gram649_right : Option (Grid 12) := box27686_10_gram649_rightRows.map Grid.ofRows
theorem box27686_10_gram649_right_eq : splitChild? row27686Orientation.signs box27686_10_gram648_left 0 0 1 7 (-42338082536306) true = box27686_10_gram649_right := by decide +kernel

def box27686_10_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram649_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_10_gram655_run0 : Option (Grid 12) := box27686_10_gram655_run0Rows.map Grid.ofRows
theorem box27686_10_gram655_run0_eq : (box27686_10_gram649_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_10_gram655_run0 := by decide +kernel

theorem box27686_10_gram655_run : box27686_10_gram649_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_10_gram655_run0 :=
  box27686_10_gram655_run0_eq

def box27686_10_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram655_run0 0 0 1 10 (89047139133544) false).map Grid.toRows)
def box27686_10_gram655_left : Option (Grid 12) := box27686_10_gram655_leftRows.map Grid.ofRows
theorem box27686_10_gram655_left_eq : splitChild? row27686Orientation.signs box27686_10_gram655_run0 0 0 1 10 (89047139133544) false = box27686_10_gram655_left := by decide +kernel

def box27686_10_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram655_run0 0 0 1 10 (89047139133544) true).map Grid.toRows)
def box27686_10_gram655_right : Option (Grid 12) := box27686_10_gram655_rightRows.map Grid.ofRows
theorem box27686_10_gram655_right_eq : splitChild? row27686Orientation.signs box27686_10_gram655_run0 0 0 1 10 (89047139133544) true = box27686_10_gram655_right := by decide +kernel

theorem box27686_10_gram678_run : box27686_10_gram648_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram648_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram648_right

def box27686_10_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram648_right 0 0 1 7 (-42338082536306) false).map Grid.toRows)
def box27686_10_gram678_left : Option (Grid 12) := box27686_10_gram678_leftRows.map Grid.ofRows
theorem box27686_10_gram678_left_eq : splitChild? row27686Orientation.signs box27686_10_gram648_right 0 0 1 7 (-42338082536306) false = box27686_10_gram678_left := by decide +kernel

def box27686_10_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram648_right 0 0 1 7 (-42338082536306) true).map Grid.toRows)
def box27686_10_gram678_right : Option (Grid 12) := box27686_10_gram678_rightRows.map Grid.ofRows
theorem box27686_10_gram678_right_eq : splitChild? row27686Orientation.signs box27686_10_gram648_right 0 0 1 7 (-42338082536306) true = box27686_10_gram678_right := by decide +kernel

theorem box27686_10_gram684_run : box27686_10_gram678_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram678_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram678_right

def box27686_10_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram678_right 0 0 1 10 (89047139133544) false).map Grid.toRows)
def box27686_10_gram684_left : Option (Grid 12) := box27686_10_gram684_leftRows.map Grid.ofRows
theorem box27686_10_gram684_left_eq : splitChild? row27686Orientation.signs box27686_10_gram678_right 0 0 1 10 (89047139133544) false = box27686_10_gram684_left := by decide +kernel

def box27686_10_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram678_right 0 0 1 10 (89047139133544) true).map Grid.toRows)
def box27686_10_gram684_right : Option (Grid 12) := box27686_10_gram684_rightRows.map Grid.ofRows
theorem box27686_10_gram684_right_eq : splitChild? row27686Orientation.signs box27686_10_gram678_right 0 0 1 10 (89047139133544) true = box27686_10_gram684_right := by decide +kernel

theorem box27686_10_gram706_run : box27686_10_gram684_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram684_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram684_right

def box27686_10_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram684_right 0 0 3 7 (97624688250760) false).map Grid.toRows)
def box27686_10_gram706_left : Option (Grid 12) := box27686_10_gram706_leftRows.map Grid.ofRows
theorem box27686_10_gram706_left_eq : splitChild? row27686Orientation.signs box27686_10_gram684_right 0 0 3 7 (97624688250760) false = box27686_10_gram706_left := by decide +kernel

def box27686_10_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram684_right 0 0 3 7 (97624688250760) true).map Grid.toRows)
def box27686_10_gram706_right : Option (Grid 12) := box27686_10_gram706_rightRows.map Grid.ofRows
theorem box27686_10_gram706_right_eq : splitChild? row27686Orientation.signs box27686_10_gram684_right 0 0 3 7 (97624688250760) true = box27686_10_gram706_right := by decide +kernel

theorem box27686_10_gram729_run : box27686_10_gram477_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram477_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram477_right

def box27686_10_gram729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram477_right 0 0 3 7 (61559657458800) false).map Grid.toRows)
def box27686_10_gram729_left : Option (Grid 12) := box27686_10_gram729_leftRows.map Grid.ofRows
theorem box27686_10_gram729_left_eq : splitChild? row27686Orientation.signs box27686_10_gram477_right 0 0 3 7 (61559657458800) false = box27686_10_gram729_left := by decide +kernel

def box27686_10_gram729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram477_right 0 0 3 7 (61559657458800) true).map Grid.toRows)
def box27686_10_gram729_right : Option (Grid 12) := box27686_10_gram729_rightRows.map Grid.ofRows
theorem box27686_10_gram729_right_eq : splitChild? row27686Orientation.signs box27686_10_gram477_right 0 0 3 7 (61559657458800) true = box27686_10_gram729_right := by decide +kernel

theorem box27686_10_gram730_run : box27686_10_gram729_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram729_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram729_left

def box27686_10_gram730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram729_left 0 0 1 7 (-65692610834926) false).map Grid.toRows)
def box27686_10_gram730_left : Option (Grid 12) := box27686_10_gram730_leftRows.map Grid.ofRows
theorem box27686_10_gram730_left_eq : splitChild? row27686Orientation.signs box27686_10_gram729_left 0 0 1 7 (-65692610834926) false = box27686_10_gram730_left := by decide +kernel

def box27686_10_gram730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram729_left 0 0 1 7 (-65692610834926) true).map Grid.toRows)
def box27686_10_gram730_right : Option (Grid 12) := box27686_10_gram730_rightRows.map Grid.ofRows
theorem box27686_10_gram730_right_eq : splitChild? row27686Orientation.signs box27686_10_gram729_left 0 0 1 7 (-65692610834926) true = box27686_10_gram730_right := by decide +kernel

theorem box27686_10_gram731_run : box27686_10_gram730_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram730_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram730_left

def box27686_10_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram730_left 0 0 1 10 (159110724029403) false).map Grid.toRows)
def box27686_10_gram731_left : Option (Grid 12) := box27686_10_gram731_leftRows.map Grid.ofRows
theorem box27686_10_gram731_left_eq : splitChild? row27686Orientation.signs box27686_10_gram730_left 0 0 1 10 (159110724029403) false = box27686_10_gram731_left := by decide +kernel

def box27686_10_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram730_left 0 0 1 10 (159110724029403) true).map Grid.toRows)
def box27686_10_gram731_right : Option (Grid 12) := box27686_10_gram731_rightRows.map Grid.ofRows
theorem box27686_10_gram731_right_eq : splitChild? row27686Orientation.signs box27686_10_gram730_left 0 0 1 10 (159110724029403) true = box27686_10_gram731_right := by decide +kernel

def box27686_10_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram731_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_10_gram732_run0 : Option (Grid 12) := box27686_10_gram732_run0Rows.map Grid.ofRows
theorem box27686_10_gram732_run0_eq : (box27686_10_gram731_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_10_gram732_run0 := by decide +kernel

theorem box27686_10_gram732_run : box27686_10_gram731_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_10_gram732_run0 :=
  box27686_10_gram732_run0_eq

def box27686_10_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram732_run0 0 0 3 7 (37516303597493) false).map Grid.toRows)
def box27686_10_gram732_left : Option (Grid 12) := box27686_10_gram732_leftRows.map Grid.ofRows
theorem box27686_10_gram732_left_eq : splitChild? row27686Orientation.signs box27686_10_gram732_run0 0 0 3 7 (37516303597493) false = box27686_10_gram732_left := by decide +kernel

def box27686_10_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram732_run0 0 0 3 7 (37516303597493) true).map Grid.toRows)
def box27686_10_gram732_right : Option (Grid 12) := box27686_10_gram732_rightRows.map Grid.ofRows
theorem box27686_10_gram732_right_eq : splitChild? row27686Orientation.signs box27686_10_gram732_run0 0 0 3 7 (37516303597493) true = box27686_10_gram732_right := by decide +kernel

theorem box27686_10_gram733_run : box27686_10_gram732_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram732_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram732_left

def box27686_10_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram732_left 0 0 1 7 (-89047139133546) false).map Grid.toRows)
def box27686_10_gram733_left : Option (Grid 12) := box27686_10_gram733_leftRows.map Grid.ofRows
theorem box27686_10_gram733_left_eq : splitChild? row27686Orientation.signs box27686_10_gram732_left 0 0 1 7 (-89047139133546) false = box27686_10_gram733_left := by decide +kernel

def box27686_10_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram732_left 0 0 1 7 (-89047139133546) true).map Grid.toRows)
def box27686_10_gram733_right : Option (Grid 12) := box27686_10_gram733_rightRows.map Grid.ofRows
theorem box27686_10_gram733_right_eq : splitChild? row27686Orientation.signs box27686_10_gram732_left 0 0 1 7 (-89047139133546) true = box27686_10_gram733_right := by decide +kernel

def box27686_10_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram733_right.bind (run row27686Orientation.signs 6 0x9230954143a7a4715471a371))).map Grid.toRows)
def box27686_10_gram755_run0 : Option (Grid 12) := box27686_10_gram755_run0Rows.map Grid.ofRows
theorem box27686_10_gram755_run0_eq : (box27686_10_gram733_right.bind (run row27686Orientation.signs 6 0x9230954143a7a4715471a371)) = box27686_10_gram755_run0 := by decide +kernel

theorem box27686_10_gram755_run : box27686_10_gram733_right.bind (run row27686Orientation.signs 6 0x9230954143a7a4715471a371) = box27686_10_gram755_run0 :=
  box27686_10_gram755_run0_eq

def box27686_10_gram755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram755_run0 0 0 1 10 (135756195730783) false).map Grid.toRows)
def box27686_10_gram755_left : Option (Grid 12) := box27686_10_gram755_leftRows.map Grid.ofRows
theorem box27686_10_gram755_left_eq : splitChild? row27686Orientation.signs box27686_10_gram755_run0 0 0 1 10 (135756195730783) false = box27686_10_gram755_left := by decide +kernel

def box27686_10_gram755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram755_run0 0 0 1 10 (135756195730783) true).map Grid.toRows)
def box27686_10_gram755_right : Option (Grid 12) := box27686_10_gram755_rightRows.map Grid.ofRows
theorem box27686_10_gram755_right_eq : splitChild? row27686Orientation.signs box27686_10_gram755_run0 0 0 1 10 (135756195730783) true = box27686_10_gram755_right := by decide +kernel

theorem box27686_10_gram778_run : box27686_10_gram732_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram732_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram732_right

def box27686_10_gram778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram732_right 0 0 1 7 (-89047139133546) false).map Grid.toRows)
def box27686_10_gram778_left : Option (Grid 12) := box27686_10_gram778_leftRows.map Grid.ofRows
theorem box27686_10_gram778_left_eq : splitChild? row27686Orientation.signs box27686_10_gram732_right 0 0 1 7 (-89047139133546) false = box27686_10_gram778_left := by decide +kernel

def box27686_10_gram778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram732_right 0 0 1 7 (-89047139133546) true).map Grid.toRows)
def box27686_10_gram778_right : Option (Grid 12) := box27686_10_gram778_rightRows.map Grid.ofRows
theorem box27686_10_gram778_right_eq : splitChild? row27686Orientation.signs box27686_10_gram732_right 0 0 1 7 (-89047139133546) true = box27686_10_gram778_right := by decide +kernel

def box27686_10_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram731_right.bind (run row27686Orientation.signs 3 0x54a1a471a351))).map Grid.toRows)
def box27686_10_gram813_run0 : Option (Grid 12) := box27686_10_gram813_run0Rows.map Grid.ofRows
theorem box27686_10_gram813_run0_eq : (box27686_10_gram731_right.bind (run row27686Orientation.signs 3 0x54a1a471a351)) = box27686_10_gram813_run0 := by decide +kernel

theorem box27686_10_gram813_run : box27686_10_gram731_right.bind (run row27686Orientation.signs 3 0x54a1a471a351) = box27686_10_gram813_run0 :=
  box27686_10_gram813_run0_eq

def box27686_10_gram813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram813_run0 0 0 3 7 (37516303597493) false).map Grid.toRows)
def box27686_10_gram813_left : Option (Grid 12) := box27686_10_gram813_leftRows.map Grid.ofRows
theorem box27686_10_gram813_left_eq : splitChild? row27686Orientation.signs box27686_10_gram813_run0 0 0 3 7 (37516303597493) false = box27686_10_gram813_left := by decide +kernel

def box27686_10_gram813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram813_run0 0 0 3 7 (37516303597493) true).map Grid.toRows)
def box27686_10_gram813_right : Option (Grid 12) := box27686_10_gram813_rightRows.map Grid.ofRows
theorem box27686_10_gram813_right_eq : splitChild? row27686Orientation.signs box27686_10_gram813_run0 0 0 3 7 (37516303597493) true = box27686_10_gram813_right := by decide +kernel

theorem box27686_10_gram848_run : box27686_10_gram730_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram730_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram730_right

def box27686_10_gram848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram730_right 0 0 1 10 (159110724029403) false).map Grid.toRows)
def box27686_10_gram848_left : Option (Grid 12) := box27686_10_gram848_leftRows.map Grid.ofRows
theorem box27686_10_gram848_left_eq : splitChild? row27686Orientation.signs box27686_10_gram730_right 0 0 1 10 (159110724029403) false = box27686_10_gram848_left := by decide +kernel

def box27686_10_gram848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram730_right 0 0 1 10 (159110724029403) true).map Grid.toRows)
def box27686_10_gram848_right : Option (Grid 12) := box27686_10_gram848_rightRows.map Grid.ofRows
theorem box27686_10_gram848_right_eq : splitChild? row27686Orientation.signs box27686_10_gram730_right 0 0 1 10 (159110724029403) true = box27686_10_gram848_right := by decide +kernel

theorem box27686_10_gram849_run : box27686_10_gram848_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram848_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram848_left

def box27686_10_gram849_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram848_left 0 0 3 7 (37516303597493) false).map Grid.toRows)
def box27686_10_gram849_left : Option (Grid 12) := box27686_10_gram849_leftRows.map Grid.ofRows
theorem box27686_10_gram849_left_eq : splitChild? row27686Orientation.signs box27686_10_gram848_left 0 0 3 7 (37516303597493) false = box27686_10_gram849_left := by decide +kernel

def box27686_10_gram849_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram848_left 0 0 3 7 (37516303597493) true).map Grid.toRows)
def box27686_10_gram849_right : Option (Grid 12) := box27686_10_gram849_rightRows.map Grid.ofRows
theorem box27686_10_gram849_right_eq : splitChild? row27686Orientation.signs box27686_10_gram848_left 0 0 3 7 (37516303597493) true = box27686_10_gram849_right := by decide +kernel

theorem box27686_10_gram867_run : box27686_10_gram849_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram849_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram849_right

def box27686_10_gram867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram849_right 0 0 1 7 (-42338082536306) false).map Grid.toRows)
def box27686_10_gram867_left : Option (Grid 12) := box27686_10_gram867_leftRows.map Grid.ofRows
theorem box27686_10_gram867_left_eq : splitChild? row27686Orientation.signs box27686_10_gram849_right 0 0 1 7 (-42338082536306) false = box27686_10_gram867_left := by decide +kernel

def box27686_10_gram867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram849_right 0 0 1 7 (-42338082536306) true).map Grid.toRows)
def box27686_10_gram867_right : Option (Grid 12) := box27686_10_gram867_rightRows.map Grid.ofRows
theorem box27686_10_gram867_right_eq : splitChild? row27686Orientation.signs box27686_10_gram849_right 0 0 1 7 (-42338082536306) true = box27686_10_gram867_right := by decide +kernel

def box27686_10_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram867_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_10_gram868_run0 : Option (Grid 12) := box27686_10_gram868_run0Rows.map Grid.ofRows
theorem box27686_10_gram868_run0_eq : (box27686_10_gram867_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_10_gram868_run0 := by decide +kernel

theorem box27686_10_gram868_run : box27686_10_gram867_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_10_gram868_run0 :=
  box27686_10_gram868_run0_eq

def box27686_10_gram868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram868_run0 0 0 1 10 (135756195730783) false).map Grid.toRows)
def box27686_10_gram868_left : Option (Grid 12) := box27686_10_gram868_leftRows.map Grid.ofRows
theorem box27686_10_gram868_left_eq : splitChild? row27686Orientation.signs box27686_10_gram868_run0 0 0 1 10 (135756195730783) false = box27686_10_gram868_left := by decide +kernel

def box27686_10_gram868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram868_run0 0 0 1 10 (135756195730783) true).map Grid.toRows)
def box27686_10_gram868_right : Option (Grid 12) := box27686_10_gram868_rightRows.map Grid.ofRows
theorem box27686_10_gram868_right_eq : splitChild? row27686Orientation.signs box27686_10_gram868_run0 0 0 1 10 (135756195730783) true = box27686_10_gram868_right := by decide +kernel

theorem box27686_10_gram923_run : box27686_10_gram729_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram729_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram729_right

def box27686_10_gram923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram729_right 0 0 1 7 (-65692610834926) false).map Grid.toRows)
def box27686_10_gram923_left : Option (Grid 12) := box27686_10_gram923_leftRows.map Grid.ofRows
theorem box27686_10_gram923_left_eq : splitChild? row27686Orientation.signs box27686_10_gram729_right 0 0 1 7 (-65692610834926) false = box27686_10_gram923_left := by decide +kernel

def box27686_10_gram923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram729_right 0 0 1 7 (-65692610834926) true).map Grid.toRows)
def box27686_10_gram923_right : Option (Grid 12) := box27686_10_gram923_rightRows.map Grid.ofRows
theorem box27686_10_gram923_right_eq : splitChild? row27686Orientation.signs box27686_10_gram729_right 0 0 1 7 (-65692610834926) true = box27686_10_gram923_right := by decide +kernel

theorem box27686_10_gram924_run : box27686_10_gram923_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram923_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram923_left

def box27686_10_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram923_left 0 0 1 10 (159110724029403) false).map Grid.toRows)
def box27686_10_gram924_left : Option (Grid 12) := box27686_10_gram924_leftRows.map Grid.ofRows
theorem box27686_10_gram924_left_eq : splitChild? row27686Orientation.signs box27686_10_gram923_left 0 0 1 10 (159110724029403) false = box27686_10_gram924_left := by decide +kernel

def box27686_10_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram923_left 0 0 1 10 (159110724029403) true).map Grid.toRows)
def box27686_10_gram924_right : Option (Grid 12) := box27686_10_gram924_rightRows.map Grid.ofRows
theorem box27686_10_gram924_right_eq : splitChild? row27686Orientation.signs box27686_10_gram923_left 0 0 1 10 (159110724029403) true = box27686_10_gram924_right := by decide +kernel

def box27686_10_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram924_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_10_gram925_run0 : Option (Grid 12) := box27686_10_gram925_run0Rows.map Grid.ofRows
theorem box27686_10_gram925_run0_eq : (box27686_10_gram924_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_10_gram925_run0 := by decide +kernel

theorem box27686_10_gram925_run : box27686_10_gram924_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_10_gram925_run0 :=
  box27686_10_gram925_run0_eq

def box27686_10_gram925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram925_run0 0 0 3 7 (85603011320107) false).map Grid.toRows)
def box27686_10_gram925_left : Option (Grid 12) := box27686_10_gram925_leftRows.map Grid.ofRows
theorem box27686_10_gram925_left_eq : splitChild? row27686Orientation.signs box27686_10_gram925_run0 0 0 3 7 (85603011320107) false = box27686_10_gram925_left := by decide +kernel

def box27686_10_gram925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram925_run0 0 0 3 7 (85603011320107) true).map Grid.toRows)
def box27686_10_gram925_right : Option (Grid 12) := box27686_10_gram925_rightRows.map Grid.ofRows
theorem box27686_10_gram925_right_eq : splitChild? row27686Orientation.signs box27686_10_gram925_run0 0 0 3 7 (85603011320107) true = box27686_10_gram925_right := by decide +kernel

theorem box27686_10_gram979_run : box27686_10_gram923_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram923_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram923_right

def box27686_10_gram979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram923_right 0 0 1 10 (159110724029403) false).map Grid.toRows)
def box27686_10_gram979_left : Option (Grid 12) := box27686_10_gram979_leftRows.map Grid.ofRows
theorem box27686_10_gram979_left_eq : splitChild? row27686Orientation.signs box27686_10_gram923_right 0 0 1 10 (159110724029403) false = box27686_10_gram979_left := by decide +kernel

def box27686_10_gram979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram923_right 0 0 1 10 (159110724029403) true).map Grid.toRows)
def box27686_10_gram979_right : Option (Grid 12) := box27686_10_gram979_rightRows.map Grid.ofRows
theorem box27686_10_gram979_right_eq : splitChild? row27686Orientation.signs box27686_10_gram923_right 0 0 1 10 (159110724029403) true = box27686_10_gram979_right := by decide +kernel

theorem box27686_10_gram980_run : box27686_10_gram979_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram979_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram979_left

def box27686_10_gram980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram979_left 0 0 3 7 (85603011320107) false).map Grid.toRows)
def box27686_10_gram980_left : Option (Grid 12) := box27686_10_gram980_leftRows.map Grid.ofRows
theorem box27686_10_gram980_left_eq : splitChild? row27686Orientation.signs box27686_10_gram979_left 0 0 3 7 (85603011320107) false = box27686_10_gram980_left := by decide +kernel

def box27686_10_gram980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram979_left 0 0 3 7 (85603011320107) true).map Grid.toRows)
def box27686_10_gram980_right : Option (Grid 12) := box27686_10_gram980_rightRows.map Grid.ofRows
theorem box27686_10_gram980_right_eq : splitChild? row27686Orientation.signs box27686_10_gram979_left 0 0 3 7 (85603011320107) true = box27686_10_gram980_right := by decide +kernel

theorem box27686_10_gram981_run : box27686_10_gram980_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram980_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram980_left

def box27686_10_gram981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram980_left 0 0 1 7 (-42338082536306) false).map Grid.toRows)
def box27686_10_gram981_left : Option (Grid 12) := box27686_10_gram981_leftRows.map Grid.ofRows
theorem box27686_10_gram981_left_eq : splitChild? row27686Orientation.signs box27686_10_gram980_left 0 0 1 7 (-42338082536306) false = box27686_10_gram981_left := by decide +kernel

def box27686_10_gram981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram980_left 0 0 1 7 (-42338082536306) true).map Grid.toRows)
def box27686_10_gram981_right : Option (Grid 12) := box27686_10_gram981_rightRows.map Grid.ofRows
theorem box27686_10_gram981_right_eq : splitChild? row27686Orientation.signs box27686_10_gram980_left 0 0 1 7 (-42338082536306) true = box27686_10_gram981_right := by decide +kernel

def box27686_10_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram981_left.bind (run row27686Orientation.signs 2 0x95415471))).map Grid.toRows)
def box27686_10_gram982_run0 : Option (Grid 12) := box27686_10_gram982_run0Rows.map Grid.ofRows
theorem box27686_10_gram982_run0_eq : (box27686_10_gram981_left.bind (run row27686Orientation.signs 2 0x95415471)) = box27686_10_gram982_run0 := by decide +kernel

theorem box27686_10_gram982_run : box27686_10_gram981_left.bind (run row27686Orientation.signs 2 0x95415471) = box27686_10_gram982_run0 :=
  box27686_10_gram982_run0_eq

def box27686_10_gram982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram982_run0 0 0 1 10 (135756195730783) false).map Grid.toRows)
def box27686_10_gram982_left : Option (Grid 12) := box27686_10_gram982_leftRows.map Grid.ofRows
theorem box27686_10_gram982_left_eq : splitChild? row27686Orientation.signs box27686_10_gram982_run0 0 0 1 10 (135756195730783) false = box27686_10_gram982_left := by decide +kernel

def box27686_10_gram982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram982_run0 0 0 1 10 (135756195730783) true).map Grid.toRows)
def box27686_10_gram982_right : Option (Grid 12) := box27686_10_gram982_rightRows.map Grid.ofRows
theorem box27686_10_gram982_right_eq : splitChild? row27686Orientation.signs box27686_10_gram982_run0 0 0 1 10 (135756195730783) true = box27686_10_gram982_right := by decide +kernel

theorem box27686_10_gram1026_run : box27686_10_gram980_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram980_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram980_right

def box27686_10_gram1026_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram980_right 0 0 1 7 (-42338082536306) false).map Grid.toRows)
def box27686_10_gram1026_left : Option (Grid 12) := box27686_10_gram1026_leftRows.map Grid.ofRows
theorem box27686_10_gram1026_left_eq : splitChild? row27686Orientation.signs box27686_10_gram980_right 0 0 1 7 (-42338082536306) false = box27686_10_gram1026_left := by decide +kernel

def box27686_10_gram1026_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram980_right 0 0 1 7 (-42338082536306) true).map Grid.toRows)
def box27686_10_gram1026_right : Option (Grid 12) := box27686_10_gram1026_rightRows.map Grid.ofRows
theorem box27686_10_gram1026_right_eq : splitChild? row27686Orientation.signs box27686_10_gram980_right 0 0 1 7 (-42338082536306) true = box27686_10_gram1026_right := by decide +kernel

theorem box27686_10_gram1074_run : box27686_10_gram392_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram392_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram392_right

def box27686_10_gram1074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram392_right 0 0 1 10 (112401667432164) false).map Grid.toRows)
def box27686_10_gram1074_left : Option (Grid 12) := box27686_10_gram1074_leftRows.map Grid.ofRows
theorem box27686_10_gram1074_left_eq : splitChild? row27686Orientation.signs box27686_10_gram392_right 0 0 1 10 (112401667432164) false = box27686_10_gram1074_left := by decide +kernel

def box27686_10_gram1074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram392_right 0 0 1 10 (112401667432164) true).map Grid.toRows)
def box27686_10_gram1074_right : Option (Grid 12) := box27686_10_gram1074_rightRows.map Grid.ofRows
theorem box27686_10_gram1074_right_eq : splitChild? row27686Orientation.signs box27686_10_gram392_right 0 0 1 10 (112401667432164) true = box27686_10_gram1074_right := by decide +kernel

theorem box27686_10_gram1075_run : box27686_10_gram1074_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram1074_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram1074_left

def box27686_10_gram1075_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1074_left 0 0 1 7 (-87447696931639) false).map Grid.toRows)
def box27686_10_gram1075_left : Option (Grid 12) := box27686_10_gram1075_leftRows.map Grid.ofRows
theorem box27686_10_gram1075_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1074_left 0 0 1 7 (-87447696931639) false = box27686_10_gram1075_left := by decide +kernel

def box27686_10_gram1075_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1074_left 0 0 1 7 (-87447696931639) true).map Grid.toRows)
def box27686_10_gram1075_right : Option (Grid 12) := box27686_10_gram1075_rightRows.map Grid.ofRows
theorem box27686_10_gram1075_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1074_left 0 0 1 7 (-87447696931639) true = box27686_10_gram1075_right := by decide +kernel

theorem box27686_10_gram1077_run : box27686_10_gram1075_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram1075_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram1075_right

def box27686_10_gram1077_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1075_right 0 0 3 7 (157733072904028) false).map Grid.toRows)
def box27686_10_gram1077_left : Option (Grid 12) := box27686_10_gram1077_leftRows.map Grid.ofRows
theorem box27686_10_gram1077_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1075_right 0 0 3 7 (157733072904028) false = box27686_10_gram1077_left := by decide +kernel

def box27686_10_gram1077_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1075_right 0 0 3 7 (157733072904028) true).map Grid.toRows)
def box27686_10_gram1077_right : Option (Grid 12) := box27686_10_gram1077_rightRows.map Grid.ofRows
theorem box27686_10_gram1077_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1075_right 0 0 3 7 (157733072904028) true = box27686_10_gram1077_right := by decide +kernel

theorem box27686_10_gram1078_run : box27686_10_gram1077_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram1077_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram1077_left

def box27686_10_gram1078_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1077_left 0 0 1 10 (65692610834925) false).map Grid.toRows)
def box27686_10_gram1078_left : Option (Grid 12) := box27686_10_gram1078_leftRows.map Grid.ofRows
theorem box27686_10_gram1078_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1077_left 0 0 1 10 (65692610834925) false = box27686_10_gram1078_left := by decide +kernel

def box27686_10_gram1078_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1077_left 0 0 1 10 (65692610834925) true).map Grid.toRows)
def box27686_10_gram1078_right : Option (Grid 12) := box27686_10_gram1078_rightRows.map Grid.ofRows
theorem box27686_10_gram1078_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1077_left 0 0 1 10 (65692610834925) true = box27686_10_gram1078_right := by decide +kernel

def box27686_10_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1078_right.bind (run row27686Orientation.signs 1 0xa381))).map Grid.toRows)
def box27686_10_gram1090_run0 : Option (Grid 12) := box27686_10_gram1090_run0Rows.map Grid.ofRows
theorem box27686_10_gram1090_run0_eq : (box27686_10_gram1078_right.bind (run row27686Orientation.signs 1 0xa381)) = box27686_10_gram1090_run0 := by decide +kernel

theorem box27686_10_gram1090_run : box27686_10_gram1078_right.bind (run row27686Orientation.signs 1 0xa381) = box27686_10_gram1090_run0 :=
  box27686_10_gram1090_run0_eq

def box27686_10_gram1090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1090_run0 0 0 1 7 (-53215625584663) false).map Grid.toRows)
def box27686_10_gram1090_left : Option (Grid 12) := box27686_10_gram1090_leftRows.map Grid.ofRows
theorem box27686_10_gram1090_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1090_run0 0 0 1 7 (-53215625584663) false = box27686_10_gram1090_left := by decide +kernel

def box27686_10_gram1090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1090_run0 0 0 1 7 (-53215625584663) true).map Grid.toRows)
def box27686_10_gram1090_right : Option (Grid 12) := box27686_10_gram1090_rightRows.map Grid.ofRows
theorem box27686_10_gram1090_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1090_run0 0 0 1 7 (-53215625584663) true = box27686_10_gram1090_right := by decide +kernel

theorem box27686_10_gram1096_run : box27686_10_gram1090_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram1090_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram1090_right

def box27686_10_gram1096_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1090_right 0 0 3 7 (133689719042721) false).map Grid.toRows)
def box27686_10_gram1096_left : Option (Grid 12) := box27686_10_gram1096_leftRows.map Grid.ofRows
theorem box27686_10_gram1096_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1090_right 0 0 3 7 (133689719042721) false = box27686_10_gram1096_left := by decide +kernel

def box27686_10_gram1096_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1090_right 0 0 3 7 (133689719042721) true).map Grid.toRows)
def box27686_10_gram1096_right : Option (Grid 12) := box27686_10_gram1096_rightRows.map Grid.ofRows
theorem box27686_10_gram1096_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1090_right 0 0 3 7 (133689719042721) true = box27686_10_gram1096_right := by decide +kernel

theorem box27686_10_gram1097_run : box27686_10_gram1096_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram1096_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram1096_left

def box27686_10_gram1097_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1096_left 0 0 1 10 (89047139133544) false).map Grid.toRows)
def box27686_10_gram1097_left : Option (Grid 12) := box27686_10_gram1097_leftRows.map Grid.ofRows
theorem box27686_10_gram1097_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1096_left 0 0 1 10 (89047139133544) false = box27686_10_gram1097_left := by decide +kernel

def box27686_10_gram1097_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1096_left 0 0 1 10 (89047139133544) true).map Grid.toRows)
def box27686_10_gram1097_right : Option (Grid 12) := box27686_10_gram1097_rightRows.map Grid.ofRows
theorem box27686_10_gram1097_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1096_left 0 0 1 10 (89047139133544) true = box27686_10_gram1097_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
