module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14881 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box14881_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14881Pattern row14881Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box14881_15_start : Option (Grid 12) := box14881_15_startRows.map Grid.ofRows
theorem box14881_15_start_eq : (some (angleStart row14881Pattern row14881Cuts (209329421742506, 209698857649439))) = box14881_15_start := by decide +kernel

def box14881_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_start.bind (run row14881Orientation.signs 12 0xb285321082b5b2852130321082b5b28582b5948040814031))).map Grid.toRows)
def box14881_15_gram0_run0 : Option (Grid 12) := box14881_15_gram0_run0Rows.map Grid.ofRows
theorem box14881_15_gram0_run0_eq : (box14881_15_start.bind (run row14881Orientation.signs 12 0xb285321082b5b2852130321082b5b28582b5948040814031)) = box14881_15_gram0_run0 := by decide +kernel

theorem box14881_15_gram0_run : box14881_15_start.bind (run row14881Orientation.signs 12 0xb285321082b5b2852130321082b5b28582b5948040814031) = box14881_15_gram0_run0 :=
  box14881_15_gram0_run0_eq

def box14881_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram0_run0 0 0 3 11 (-134238624684992) false).map Grid.toRows)
def box14881_15_gram0_left : Option (Grid 12) := box14881_15_gram0_leftRows.map Grid.ofRows
theorem box14881_15_gram0_left_eq : splitChild? row14881Orientation.signs box14881_15_gram0_run0 0 0 3 11 (-134238624684992) false = box14881_15_gram0_left := by decide +kernel

def box14881_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram0_run0 0 0 3 11 (-134238624684992) true).map Grid.toRows)
def box14881_15_gram0_right : Option (Grid 12) := box14881_15_gram0_rightRows.map Grid.ofRows
theorem box14881_15_gram0_right_eq : splitChild? row14881Orientation.signs box14881_15_gram0_run0 0 0 3 11 (-134238624684992) true = box14881_15_gram0_right := by decide +kernel

theorem box14881_15_gram4_run : box14881_15_gram0_right.bind (run row14881Orientation.signs 0 0x0) = box14881_15_gram0_right :=
  run_from_zero row14881Orientation.signs 0 box14881_15_gram0_right

def box14881_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram0_right 0 0 1 11 (100623140211460) false).map Grid.toRows)
def box14881_15_gram4_left : Option (Grid 12) := box14881_15_gram4_leftRows.map Grid.ofRows
theorem box14881_15_gram4_left_eq : splitChild? row14881Orientation.signs box14881_15_gram0_right 0 0 1 11 (100623140211460) false = box14881_15_gram4_left := by decide +kernel

def box14881_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram0_right 0 0 1 11 (100623140211460) true).map Grid.toRows)
def box14881_15_gram4_right : Option (Grid 12) := box14881_15_gram4_rightRows.map Grid.ofRows
theorem box14881_15_gram4_right_eq : splitChild? row14881Orientation.signs box14881_15_gram0_right 0 0 1 11 (100623140211460) true = box14881_15_gram4_right := by decide +kernel

theorem box14881_15_gram24_run : box14881_15_gram4_right.bind (run row14881Orientation.signs 0 0x0) = box14881_15_gram4_right :=
  run_from_zero row14881Orientation.signs 0 box14881_15_gram4_right

def box14881_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram4_right 0 0 3 11 (-96508508202769) false).map Grid.toRows)
def box14881_15_gram24_left : Option (Grid 12) := box14881_15_gram24_leftRows.map Grid.ofRows
theorem box14881_15_gram24_left_eq : splitChild? row14881Orientation.signs box14881_15_gram4_right 0 0 3 11 (-96508508202769) false = box14881_15_gram24_left := by decide +kernel

def box14881_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram4_right 0 0 3 11 (-96508508202769) true).map Grid.toRows)
def box14881_15_gram24_right : Option (Grid 12) := box14881_15_gram24_rightRows.map Grid.ofRows
theorem box14881_15_gram24_right_eq : splitChild? row14881Orientation.signs box14881_15_gram4_right 0 0 3 11 (-96508508202769) true = box14881_15_gram24_right := by decide +kernel

theorem box14881_15_gram32_run : box14881_15_gram24_right.bind (run row14881Orientation.signs 0 0x0) = box14881_15_gram24_right :=
  run_from_zero row14881Orientation.signs 0 box14881_15_gram24_right

def box14881_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram24_right 0 0 1 11 (128389953667348) false).map Grid.toRows)
def box14881_15_gram32_left : Option (Grid 12) := box14881_15_gram32_leftRows.map Grid.ofRows
theorem box14881_15_gram32_left_eq : splitChild? row14881Orientation.signs box14881_15_gram24_right 0 0 1 11 (128389953667348) false = box14881_15_gram32_left := by decide +kernel

def box14881_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram24_right 0 0 1 11 (128389953667348) true).map Grid.toRows)
def box14881_15_gram32_right : Option (Grid 12) := box14881_15_gram32_rightRows.map Grid.ofRows
theorem box14881_15_gram32_right_eq : splitChild? row14881Orientation.signs box14881_15_gram24_right 0 0 1 11 (128389953667348) true = box14881_15_gram32_right := by decide +kernel

theorem box14881_15_gram33_run : box14881_15_gram32_left.bind (run row14881Orientation.signs 0 0x0) = box14881_15_gram32_left :=
  run_from_zero row14881Orientation.signs 0 box14881_15_gram32_left

def box14881_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram32_left 0 0 3 11 (-79375959093595) false).map Grid.toRows)
def box14881_15_gram33_left : Option (Grid 12) := box14881_15_gram33_leftRows.map Grid.ofRows
theorem box14881_15_gram33_left_eq : splitChild? row14881Orientation.signs box14881_15_gram32_left 0 0 3 11 (-79375959093595) false = box14881_15_gram33_left := by decide +kernel

def box14881_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram32_left 0 0 3 11 (-79375959093595) true).map Grid.toRows)
def box14881_15_gram33_right : Option (Grid 12) := box14881_15_gram33_rightRows.map Grid.ofRows
theorem box14881_15_gram33_right_eq : splitChild? row14881Orientation.signs box14881_15_gram32_left 0 0 3 11 (-79375959093595) true = box14881_15_gram33_right := by decide +kernel

theorem box14881_15_gram34_run : box14881_15_gram33_left.bind (run row14881Orientation.signs 0 0x0) = box14881_15_gram33_left :=
  run_from_zero row14881Orientation.signs 0 box14881_15_gram33_left

def box14881_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram33_left 0 0 1 11 (114506546939404) false).map Grid.toRows)
def box14881_15_gram34_left : Option (Grid 12) := box14881_15_gram34_leftRows.map Grid.ofRows
theorem box14881_15_gram34_left_eq : splitChild? row14881Orientation.signs box14881_15_gram33_left 0 0 1 11 (114506546939404) false = box14881_15_gram34_left := by decide +kernel

def box14881_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram33_left 0 0 1 11 (114506546939404) true).map Grid.toRows)
def box14881_15_gram34_right : Option (Grid 12) := box14881_15_gram34_rightRows.map Grid.ofRows
theorem box14881_15_gram34_right_eq : splitChild? row14881Orientation.signs box14881_15_gram33_left 0 0 1 11 (114506546939404) true = box14881_15_gram34_right := by decide +kernel

theorem box14881_15_gram35_run : box14881_15_gram34_left.bind (run row14881Orientation.signs 0 0x0) = box14881_15_gram34_left :=
  run_from_zero row14881Orientation.signs 0 box14881_15_gram34_left

def box14881_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram34_left 0 0 3 11 (-87942233648182) false).map Grid.toRows)
def box14881_15_gram35_left : Option (Grid 12) := box14881_15_gram35_leftRows.map Grid.ofRows
theorem box14881_15_gram35_left_eq : splitChild? row14881Orientation.signs box14881_15_gram34_left 0 0 3 11 (-87942233648182) false = box14881_15_gram35_left := by decide +kernel

def box14881_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram34_left 0 0 3 11 (-87942233648182) true).map Grid.toRows)
def box14881_15_gram35_right : Option (Grid 12) := box14881_15_gram35_rightRows.map Grid.ofRows
theorem box14881_15_gram35_right_eq : splitChild? row14881Orientation.signs box14881_15_gram34_left 0 0 3 11 (-87942233648182) true = box14881_15_gram35_right := by decide +kernel

def box14881_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram33_right.bind (run row14881Orientation.signs 8 0xb397b097978387b3b397978387b3b973))).map Grid.toRows)
def box14881_15_gram69_run0 : Option (Grid 12) := box14881_15_gram69_run0Rows.map Grid.ofRows
theorem box14881_15_gram69_run0_eq : (box14881_15_gram33_right.bind (run row14881Orientation.signs 8 0xb397b097978387b3b397978387b3b973)) = box14881_15_gram69_run0 := by decide +kernel

theorem box14881_15_gram69_run : box14881_15_gram33_right.bind (run row14881Orientation.signs 8 0xb397b097978387b3b397978387b3b973) = box14881_15_gram69_run0 :=
  box14881_15_gram69_run0_eq

def box14881_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram69_run0 0 0 1 11 (114506546939404) false).map Grid.toRows)
def box14881_15_gram69_left : Option (Grid 12) := box14881_15_gram69_leftRows.map Grid.ofRows
theorem box14881_15_gram69_left_eq : splitChild? row14881Orientation.signs box14881_15_gram69_run0 0 0 1 11 (114506546939404) false = box14881_15_gram69_left := by decide +kernel

def box14881_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram69_run0 0 0 1 11 (114506546939404) true).map Grid.toRows)
def box14881_15_gram69_right : Option (Grid 12) := box14881_15_gram69_rightRows.map Grid.ofRows
theorem box14881_15_gram69_right_eq : splitChild? row14881Orientation.signs box14881_15_gram69_run0 0 0 1 11 (114506546939404) true = box14881_15_gram69_right := by decide +kernel

def box14881_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram69_right.bind (run row14881Orientation.signs 1 0x51b7))).map Grid.toRows)
def box14881_15_gram85_run0 : Option (Grid 12) := box14881_15_gram85_run0Rows.map Grid.ofRows
theorem box14881_15_gram85_run0_eq : (box14881_15_gram69_right.bind (run row14881Orientation.signs 1 0x51b7)) = box14881_15_gram85_run0 := by decide +kernel

theorem box14881_15_gram85_run : box14881_15_gram69_right.bind (run row14881Orientation.signs 1 0x51b7) = box14881_15_gram85_run0 :=
  box14881_15_gram85_run0_eq

def box14881_15_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram85_run0 0 0 1 11 (121448250303376) false).map Grid.toRows)
def box14881_15_gram85_left : Option (Grid 12) := box14881_15_gram85_leftRows.map Grid.ofRows
theorem box14881_15_gram85_left_eq : splitChild? row14881Orientation.signs box14881_15_gram85_run0 0 0 1 11 (121448250303376) false = box14881_15_gram85_left := by decide +kernel

def box14881_15_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram85_run0 0 0 1 11 (121448250303376) true).map Grid.toRows)
def box14881_15_gram85_right : Option (Grid 12) := box14881_15_gram85_rightRows.map Grid.ofRows
theorem box14881_15_gram85_right_eq : splitChild? row14881Orientation.signs box14881_15_gram85_run0 0 0 1 11 (121448250303376) true = box14881_15_gram85_right := by decide +kernel

def box14881_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram85_left.bind (run row14881Orientation.signs 1 0x54b1))).map Grid.toRows)
def box14881_15_gram86_run0 : Option (Grid 12) := box14881_15_gram86_run0Rows.map Grid.ofRows
theorem box14881_15_gram86_run0_eq : (box14881_15_gram85_left.bind (run row14881Orientation.signs 1 0x54b1)) = box14881_15_gram86_run0 := by decide +kernel

theorem box14881_15_gram86_run : box14881_15_gram85_left.bind (run row14881Orientation.signs 1 0x54b1) = box14881_15_gram86_run0 :=
  box14881_15_gram86_run0_eq

def box14881_15_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram86_run0 0 0 3 11 (-73735091175479) false).map Grid.toRows)
def box14881_15_gram86_left : Option (Grid 12) := box14881_15_gram86_leftRows.map Grid.ofRows
theorem box14881_15_gram86_left_eq : splitChild? row14881Orientation.signs box14881_15_gram86_run0 0 0 3 11 (-73735091175479) false = box14881_15_gram86_left := by decide +kernel

def box14881_15_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram86_run0 0 0 3 11 (-73735091175479) true).map Grid.toRows)
def box14881_15_gram86_right : Option (Grid 12) := box14881_15_gram86_rightRows.map Grid.ofRows
theorem box14881_15_gram86_right_eq : splitChild? row14881Orientation.signs box14881_15_gram86_run0 0 0 3 11 (-73735091175479) true = box14881_15_gram86_right := by decide +kernel

def box14881_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram86_left.bind (run row14881Orientation.signs 1 0x53b8))).map Grid.toRows)
def box14881_15_gram87_run0 : Option (Grid 12) := box14881_15_gram87_run0Rows.map Grid.ofRows
theorem box14881_15_gram87_run0_eq : (box14881_15_gram86_left.bind (run row14881Orientation.signs 1 0x53b8)) = box14881_15_gram87_run0 := by decide +kernel

theorem box14881_15_gram87_run : box14881_15_gram86_left.bind (run row14881Orientation.signs 1 0x53b8) = box14881_15_gram87_run0 :=
  box14881_15_gram87_run0_eq

def box14881_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram87_run0 0 0 1 11 (117977398621390) false).map Grid.toRows)
def box14881_15_gram87_left : Option (Grid 12) := box14881_15_gram87_leftRows.map Grid.ofRows
theorem box14881_15_gram87_left_eq : splitChild? row14881Orientation.signs box14881_15_gram87_run0 0 0 1 11 (117977398621390) false = box14881_15_gram87_left := by decide +kernel

def box14881_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram87_run0 0 0 1 11 (117977398621390) true).map Grid.toRows)
def box14881_15_gram87_right : Option (Grid 12) := box14881_15_gram87_rightRows.map Grid.ofRows
theorem box14881_15_gram87_right_eq : splitChild? row14881Orientation.signs box14881_15_gram87_run0 0 0 1 11 (117977398621390) true = box14881_15_gram87_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
