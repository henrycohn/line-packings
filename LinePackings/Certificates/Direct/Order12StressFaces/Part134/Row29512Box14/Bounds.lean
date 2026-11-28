module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29512 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box29512_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29512Pattern row29512Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box29512_14_start : Option (Grid 12) := box29512_14_startRows.map Grid.ofRows
theorem box29512_14_start_eq : (some (angleStart row29512Pattern row29512Cuts (208959985835573, 209329421742506))) = box29512_14_start := by decide +kernel

def box29512_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_start.bind (run row29512Orientation.signs 8 0xba86a986a153a0434270734071407310))).map Grid.toRows)
def box29512_14_gram0_run0 : Option (Grid 12) := box29512_14_gram0_run0Rows.map Grid.ofRows
theorem box29512_14_gram0_run0_eq : (box29512_14_start.bind (run row29512Orientation.signs 8 0xba86a986a153a0434270734071407310)) = box29512_14_gram0_run0 := by decide +kernel

theorem box29512_14_gram0_run : box29512_14_start.bind (run row29512Orientation.signs 8 0xba86a986a153a0434270734071407310) = box29512_14_gram0_run0 :=
  box29512_14_gram0_run0_eq

def box29512_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram0_run0 0 0 4 8 (-119053892000608) false).map Grid.toRows)
def box29512_14_gram0_left : Option (Grid 12) := box29512_14_gram0_leftRows.map Grid.ofRows
theorem box29512_14_gram0_left_eq : splitChild? row29512Orientation.signs box29512_14_gram0_run0 0 0 4 8 (-119053892000608) false = box29512_14_gram0_left := by decide +kernel

def box29512_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram0_run0 0 0 4 8 (-119053892000608) true).map Grid.toRows)
def box29512_14_gram0_right : Option (Grid 12) := box29512_14_gram0_rightRows.map Grid.ofRows
theorem box29512_14_gram0_right_eq : splitChild? row29512Orientation.signs box29512_14_gram0_run0 0 0 4 8 (-119053892000608) true = box29512_14_gram0_right := by decide +kernel

theorem box29512_14_gram1_run : box29512_14_gram0_left.bind (run row29512Orientation.signs 0 0x0) = box29512_14_gram0_left :=
  run_from_zero row29512Orientation.signs 0 box29512_14_gram0_left

def box29512_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram0_left 0 0 0 8 (121023470286590) false).map Grid.toRows)
def box29512_14_gram1_left : Option (Grid 12) := box29512_14_gram1_leftRows.map Grid.ofRows
theorem box29512_14_gram1_left_eq : splitChild? row29512Orientation.signs box29512_14_gram0_left 0 0 0 8 (121023470286590) false = box29512_14_gram1_left := by decide +kernel

def box29512_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram0_left 0 0 0 8 (121023470286590) true).map Grid.toRows)
def box29512_14_gram1_right : Option (Grid 12) := box29512_14_gram1_rightRows.map Grid.ofRows
theorem box29512_14_gram1_right_eq : splitChild? row29512Orientation.signs box29512_14_gram0_left 0 0 0 8 (121023470286590) true = box29512_14_gram1_right := by decide +kernel

theorem box29512_14_gram9_run : box29512_14_gram1_right.bind (run row29512Orientation.signs 0 0x0) = box29512_14_gram1_right :=
  run_from_zero row29512Orientation.signs 0 box29512_14_gram1_right

def box29512_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram1_right 0 0 4 8 (-164191656871557) false).map Grid.toRows)
def box29512_14_gram9_left : Option (Grid 12) := box29512_14_gram9_leftRows.map Grid.ofRows
theorem box29512_14_gram9_left_eq : splitChild? row29512Orientation.signs box29512_14_gram1_right 0 0 4 8 (-164191656871557) false = box29512_14_gram9_left := by decide +kernel

def box29512_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram1_right 0 0 4 8 (-164191656871557) true).map Grid.toRows)
def box29512_14_gram9_right : Option (Grid 12) := box29512_14_gram9_rightRows.map Grid.ofRows
theorem box29512_14_gram9_right_eq : splitChild? row29512Orientation.signs box29512_14_gram1_right 0 0 4 8 (-164191656871557) true = box29512_14_gram9_right := by decide +kernel

theorem box29512_14_gram11_run : box29512_14_gram9_right.bind (run row29512Orientation.signs 0 0x0) = box29512_14_gram9_right :=
  run_from_zero row29512Orientation.signs 0 box29512_14_gram9_right

def box29512_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram9_right 0 0 0 8 (165176446014548) false).map Grid.toRows)
def box29512_14_gram11_left : Option (Grid 12) := box29512_14_gram11_leftRows.map Grid.ofRows
theorem box29512_14_gram11_left_eq : splitChild? row29512Orientation.signs box29512_14_gram9_right 0 0 0 8 (165176446014548) false = box29512_14_gram11_left := by decide +kernel

def box29512_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram9_right 0 0 0 8 (165176446014548) true).map Grid.toRows)
def box29512_14_gram11_right : Option (Grid 12) := box29512_14_gram11_rightRows.map Grid.ofRows
theorem box29512_14_gram11_right_eq : splitChild? row29512Orientation.signs box29512_14_gram9_right 0 0 0 8 (165176446014548) true = box29512_14_gram11_right := by decide +kernel

theorem box29512_14_gram52_run : box29512_14_gram0_right.bind (run row29512Orientation.signs 0 0x0) = box29512_14_gram0_right :=
  run_from_zero row29512Orientation.signs 0 box29512_14_gram0_right

def box29512_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram0_right 0 0 0 8 (121023470286590) false).map Grid.toRows)
def box29512_14_gram52_left : Option (Grid 12) := box29512_14_gram52_leftRows.map Grid.ofRows
theorem box29512_14_gram52_left_eq : splitChild? row29512Orientation.signs box29512_14_gram0_right 0 0 0 8 (121023470286590) false = box29512_14_gram52_left := by decide +kernel

def box29512_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram0_right 0 0 0 8 (121023470286590) true).map Grid.toRows)
def box29512_14_gram52_right : Option (Grid 12) := box29512_14_gram52_rightRows.map Grid.ofRows
theorem box29512_14_gram52_right_eq : splitChild? row29512Orientation.signs box29512_14_gram0_right 0 0 0 8 (121023470286590) true = box29512_14_gram52_right := by decide +kernel

theorem box29512_14_gram60_run : box29512_14_gram52_right.bind (run row29512Orientation.signs 0 0x0) = box29512_14_gram52_right :=
  run_from_zero row29512Orientation.signs 0 box29512_14_gram52_right

def box29512_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram52_right 0 0 4 8 (-73916127129659) false).map Grid.toRows)
def box29512_14_gram60_left : Option (Grid 12) := box29512_14_gram60_leftRows.map Grid.ofRows
theorem box29512_14_gram60_left_eq : splitChild? row29512Orientation.signs box29512_14_gram52_right 0 0 4 8 (-73916127129659) false = box29512_14_gram60_left := by decide +kernel

def box29512_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram52_right 0 0 4 8 (-73916127129659) true).map Grid.toRows)
def box29512_14_gram60_right : Option (Grid 12) := box29512_14_gram60_rightRows.map Grid.ofRows
theorem box29512_14_gram60_right_eq : splitChild? row29512Orientation.signs box29512_14_gram52_right 0 0 4 8 (-73916127129659) true = box29512_14_gram60_right := by decide +kernel

theorem box29512_14_gram61_run : box29512_14_gram60_left.bind (run row29512Orientation.signs 0 0x0) = box29512_14_gram60_left :=
  run_from_zero row29512Orientation.signs 0 box29512_14_gram60_left

def box29512_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram60_left 0 0 0 8 (165176446014548) false).map Grid.toRows)
def box29512_14_gram61_left : Option (Grid 12) := box29512_14_gram61_leftRows.map Grid.ofRows
theorem box29512_14_gram61_left_eq : splitChild? row29512Orientation.signs box29512_14_gram60_left 0 0 0 8 (165176446014548) false = box29512_14_gram61_left := by decide +kernel

def box29512_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram60_left 0 0 0 8 (165176446014548) true).map Grid.toRows)
def box29512_14_gram61_right : Option (Grid 12) := box29512_14_gram61_rightRows.map Grid.ofRows
theorem box29512_14_gram61_right_eq : splitChild? row29512Orientation.signs box29512_14_gram60_left 0 0 0 8 (165176446014548) true = box29512_14_gram61_right := by decide +kernel

def box29512_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram61_right.bind (run row29512Orientation.signs 1 0x8340))).map Grid.toRows)
def box29512_14_gram75_run0 : Option (Grid 12) := box29512_14_gram75_run0Rows.map Grid.ofRows
theorem box29512_14_gram75_run0_eq : (box29512_14_gram61_right.bind (run row29512Orientation.signs 1 0x8340)) = box29512_14_gram75_run0 := by decide +kernel

theorem box29512_14_gram75_run : box29512_14_gram61_right.bind (run row29512Orientation.signs 1 0x8340) = box29512_14_gram75_run0 :=
  box29512_14_gram75_run0_eq

def box29512_14_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram75_run0 0 0 4 8 (-96485009565134) false).map Grid.toRows)
def box29512_14_gram75_left : Option (Grid 12) := box29512_14_gram75_leftRows.map Grid.ofRows
theorem box29512_14_gram75_left_eq : splitChild? row29512Orientation.signs box29512_14_gram75_run0 0 0 4 8 (-96485009565134) false = box29512_14_gram75_left := by decide +kernel

def box29512_14_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram75_run0 0 0 4 8 (-96485009565134) true).map Grid.toRows)
def box29512_14_gram75_right : Option (Grid 12) := box29512_14_gram75_rightRows.map Grid.ofRows
theorem box29512_14_gram75_right_eq : splitChild? row29512Orientation.signs box29512_14_gram75_run0 0 0 4 8 (-96485009565134) true = box29512_14_gram75_right := by decide +kernel

theorem box29512_14_gram133_run : box29512_14_gram75_right.bind (run row29512Orientation.signs 0 0x0) = box29512_14_gram75_right :=
  run_from_zero row29512Orientation.signs 0 box29512_14_gram75_right

def box29512_14_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram75_right 0 0 0 8 (187252933878527) false).map Grid.toRows)
def box29512_14_gram133_left : Option (Grid 12) := box29512_14_gram133_leftRows.map Grid.ofRows
theorem box29512_14_gram133_left_eq : splitChild? row29512Orientation.signs box29512_14_gram75_right 0 0 0 8 (187252933878527) false = box29512_14_gram133_left := by decide +kernel

def box29512_14_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram75_right 0 0 0 8 (187252933878527) true).map Grid.toRows)
def box29512_14_gram133_right : Option (Grid 12) := box29512_14_gram133_rightRows.map Grid.ofRows
theorem box29512_14_gram133_right_eq : splitChild? row29512Orientation.signs box29512_14_gram75_right 0 0 0 8 (187252933878527) true = box29512_14_gram133_right := by decide +kernel

def box29512_14_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram133_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
def box29512_14_gram149_run0 : Option (Grid 12) := box29512_14_gram149_run0Rows.map Grid.ofRows
theorem box29512_14_gram149_run0_eq : (box29512_14_gram133_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_14_gram149_run0 := by decide +kernel

theorem box29512_14_gram149_run : box29512_14_gram133_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_14_gram149_run0 :=
  box29512_14_gram149_run0_eq

def box29512_14_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram149_run0 0 0 4 8 (-85200568347397) false).map Grid.toRows)
def box29512_14_gram149_left : Option (Grid 12) := box29512_14_gram149_leftRows.map Grid.ofRows
theorem box29512_14_gram149_left_eq : splitChild? row29512Orientation.signs box29512_14_gram149_run0 0 0 4 8 (-85200568347397) false = box29512_14_gram149_left := by decide +kernel

def box29512_14_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram149_run0 0 0 4 8 (-85200568347397) true).map Grid.toRows)
def box29512_14_gram149_right : Option (Grid 12) := box29512_14_gram149_rightRows.map Grid.ofRows
theorem box29512_14_gram149_right_eq : splitChild? row29512Orientation.signs box29512_14_gram149_run0 0 0 4 8 (-85200568347397) true = box29512_14_gram149_right := by decide +kernel

def box29512_14_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram60_right.bind (run row29512Orientation.signs 1 0x64a8))).map Grid.toRows)
def box29512_14_gram186_run0 : Option (Grid 12) := box29512_14_gram186_run0Rows.map Grid.ofRows
theorem box29512_14_gram186_run0_eq : (box29512_14_gram60_right.bind (run row29512Orientation.signs 1 0x64a8)) = box29512_14_gram186_run0 := by decide +kernel

theorem box29512_14_gram186_run : box29512_14_gram60_right.bind (run row29512Orientation.signs 1 0x64a8) = box29512_14_gram186_run0 :=
  box29512_14_gram186_run0_eq

def box29512_14_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram186_run0 0 0 0 8 (165176446014548) false).map Grid.toRows)
def box29512_14_gram186_left : Option (Grid 12) := box29512_14_gram186_leftRows.map Grid.ofRows
theorem box29512_14_gram186_left_eq : splitChild? row29512Orientation.signs box29512_14_gram186_run0 0 0 0 8 (165176446014548) false = box29512_14_gram186_left := by decide +kernel

def box29512_14_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram186_run0 0 0 0 8 (165176446014548) true).map Grid.toRows)
def box29512_14_gram186_right : Option (Grid 12) := box29512_14_gram186_rightRows.map Grid.ofRows
theorem box29512_14_gram186_right_eq : splitChild? row29512Orientation.signs box29512_14_gram186_run0 0 0 0 8 (165176446014548) true = box29512_14_gram186_right := by decide +kernel

def box29512_14_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram186_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
def box29512_14_gram192_run0 : Option (Grid 12) := box29512_14_gram192_run0Rows.map Grid.ofRows
theorem box29512_14_gram192_run0_eq : (box29512_14_gram186_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_14_gram192_run0 := by decide +kernel

theorem box29512_14_gram192_run : box29512_14_gram186_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_14_gram192_run0 :=
  box29512_14_gram192_run0_eq

def box29512_14_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram192_run0 0 0 4 8 (-51347244694185) false).map Grid.toRows)
def box29512_14_gram192_left : Option (Grid 12) := box29512_14_gram192_leftRows.map Grid.ofRows
theorem box29512_14_gram192_left_eq : splitChild? row29512Orientation.signs box29512_14_gram192_run0 0 0 4 8 (-51347244694185) false = box29512_14_gram192_left := by decide +kernel

def box29512_14_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram192_run0 0 0 4 8 (-51347244694185) true).map Grid.toRows)
def box29512_14_gram192_right : Option (Grid 12) := box29512_14_gram192_rightRows.map Grid.ofRows
theorem box29512_14_gram192_right_eq : splitChild? row29512Orientation.signs box29512_14_gram192_run0 0 0 4 8 (-51347244694185) true = box29512_14_gram192_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
