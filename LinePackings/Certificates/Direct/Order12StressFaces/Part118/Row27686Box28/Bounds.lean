module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_28_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (208959985835573, 209144703789039)))).map Grid.toRows)
def box27686_28_start : Option (Grid 12) := box27686_28_startRows.map Grid.ofRows
theorem box27686_28_start_eq : (some (angleStart row27686Pattern row27686Cuts (208959985835573, 209144703789039))) = box27686_28_start := by decide +kernel

def box27686_28_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_start.bind (run row27686Orientation.signs 3 0xb76243909140))).map Grid.toRows)
def box27686_28_gram0_run0 : Option (Grid 12) := box27686_28_gram0_run0Rows.map Grid.ofRows
theorem box27686_28_gram0_run0_eq : (box27686_28_start.bind (run row27686Orientation.signs 3 0xb76243909140)) = box27686_28_gram0_run0 := by decide +kernel

theorem box27686_28_gram0_run : box27686_28_start.bind (run row27686Orientation.signs 3 0xb76243909140) = box27686_28_gram0_run0 :=
  box27686_28_gram0_run0_eq

def box27686_28_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram0_run0 0 0 3 7 (20955660561612) false).map Grid.toRows)
def box27686_28_gram0_left : Option (Grid 12) := box27686_28_gram0_leftRows.map Grid.ofRows
theorem box27686_28_gram0_left_eq : splitChild? row27686Orientation.signs box27686_28_gram0_run0 0 0 3 7 (20955660561612) false = box27686_28_gram0_left := by decide +kernel

def box27686_28_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram0_run0 0 0 3 7 (20955660561612) true).map Grid.toRows)
def box27686_28_gram0_right : Option (Grid 12) := box27686_28_gram0_rightRows.map Grid.ofRows
theorem box27686_28_gram0_right_eq : splitChild? row27686Orientation.signs box27686_28_gram0_run0 0 0 3 7 (20955660561612) true = box27686_28_gram0_right := by decide +kernel

theorem box27686_28_gram1_run : box27686_28_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram0_left

def box27686_28_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram0_left 0 0 3 7 (-73138861052102) false).map Grid.toRows)
def box27686_28_gram1_left : Option (Grid 12) := box27686_28_gram1_leftRows.map Grid.ofRows
theorem box27686_28_gram1_left_eq : splitChild? row27686Orientation.signs box27686_28_gram0_left 0 0 3 7 (-73138861052102) false = box27686_28_gram1_left := by decide +kernel

def box27686_28_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram0_left 0 0 3 7 (-73138861052102) true).map Grid.toRows)
def box27686_28_gram1_right : Option (Grid 12) := box27686_28_gram1_rightRows.map Grid.ofRows
theorem box27686_28_gram1_right_eq : splitChild? row27686Orientation.signs box27686_28_gram0_left 0 0 3 7 (-73138861052102) true = box27686_28_gram1_right := by decide +kernel

theorem box27686_28_gram33_run : box27686_28_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1_right

def box27686_28_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1_right 0 0 1 7 (-118961533023875) false).map Grid.toRows)
def box27686_28_gram33_left : Option (Grid 12) := box27686_28_gram33_leftRows.map Grid.ofRows
theorem box27686_28_gram33_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1_right 0 0 1 7 (-118961533023875) false = box27686_28_gram33_left := by decide +kernel

def box27686_28_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1_right 0 0 1 7 (-118961533023875) true).map Grid.toRows)
def box27686_28_gram33_right : Option (Grid 12) := box27686_28_gram33_rightRows.map Grid.ofRows
theorem box27686_28_gram33_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1_right 0 0 1 7 (-118961533023875) true = box27686_28_gram33_right := by decide +kernel

theorem box27686_28_gram34_run : box27686_28_gram33_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram33_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram33_left

def box27686_28_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram33_left 0 0 1 10 (118961533023874) false).map Grid.toRows)
def box27686_28_gram34_left : Option (Grid 12) := box27686_28_gram34_leftRows.map Grid.ofRows
theorem box27686_28_gram34_left_eq : splitChild? row27686Orientation.signs box27686_28_gram33_left 0 0 1 10 (118961533023874) false = box27686_28_gram34_left := by decide +kernel

def box27686_28_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram33_left 0 0 1 10 (118961533023874) true).map Grid.toRows)
def box27686_28_gram34_right : Option (Grid 12) := box27686_28_gram34_rightRows.map Grid.ofRows
theorem box27686_28_gram34_right_eq : splitChild? row27686Orientation.signs box27686_28_gram33_left 0 0 1 10 (118961533023874) true = box27686_28_gram34_right := by decide +kernel

theorem box27686_28_gram35_run : box27686_28_gram34_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram34_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram34_left

def box27686_28_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram34_left 0 0 3 7 (-26091600245245) false).map Grid.toRows)
def box27686_28_gram35_left : Option (Grid 12) := box27686_28_gram35_leftRows.map Grid.ofRows
theorem box27686_28_gram35_left_eq : splitChild? row27686Orientation.signs box27686_28_gram34_left 0 0 3 7 (-26091600245245) false = box27686_28_gram35_left := by decide +kernel

def box27686_28_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram34_left 0 0 3 7 (-26091600245245) true).map Grid.toRows)
def box27686_28_gram35_right : Option (Grid 12) := box27686_28_gram35_rightRows.map Grid.ofRows
theorem box27686_28_gram35_right_eq : splitChild? row27686Orientation.signs box27686_28_gram34_left 0 0 3 7 (-26091600245245) true = box27686_28_gram35_right := by decide +kernel

theorem box27686_28_gram122_run : box27686_28_gram34_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram34_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram34_right

def box27686_28_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram34_right 0 0 3 7 (-26091600245245) false).map Grid.toRows)
def box27686_28_gram122_left : Option (Grid 12) := box27686_28_gram122_leftRows.map Grid.ofRows
theorem box27686_28_gram122_left_eq : splitChild? row27686Orientation.signs box27686_28_gram34_right 0 0 3 7 (-26091600245245) false = box27686_28_gram122_left := by decide +kernel

def box27686_28_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram34_right 0 0 3 7 (-26091600245245) true).map Grid.toRows)
def box27686_28_gram122_right : Option (Grid 12) := box27686_28_gram122_rightRows.map Grid.ofRows
theorem box27686_28_gram122_right_eq : splitChild? row27686Orientation.signs box27686_28_gram34_right 0 0 3 7 (-26091600245245) true = box27686_28_gram122_right := by decide +kernel

def box27686_28_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram122_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
def box27686_28_gram123_run0 : Option (Grid 12) := box27686_28_gram123_run0Rows.map Grid.ofRows
theorem box27686_28_gram123_run0_eq : (box27686_28_gram122_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_28_gram123_run0 := by decide +kernel

theorem box27686_28_gram123_run : box27686_28_gram122_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_28_gram123_run0 :=
  box27686_28_gram123_run0_eq

def box27686_28_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram123_run0 0 0 1 10 (164053118406456) false).map Grid.toRows)
def box27686_28_gram123_left : Option (Grid 12) := box27686_28_gram123_leftRows.map Grid.ofRows
theorem box27686_28_gram123_left_eq : splitChild? row27686Orientation.signs box27686_28_gram123_run0 0 0 1 10 (164053118406456) false = box27686_28_gram123_left := by decide +kernel

def box27686_28_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram123_run0 0 0 1 10 (164053118406456) true).map Grid.toRows)
def box27686_28_gram123_right : Option (Grid 12) := box27686_28_gram123_rightRows.map Grid.ofRows
theorem box27686_28_gram123_right_eq : splitChild? row27686Orientation.signs box27686_28_gram123_run0 0 0 1 10 (164053118406456) true = box27686_28_gram123_right := by decide +kernel

theorem box27686_28_gram124_run : box27686_28_gram123_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram123_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram123_left

def box27686_28_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram123_left 0 0 1 7 (-164053118406457) false).map Grid.toRows)
def box27686_28_gram124_left : Option (Grid 12) := box27686_28_gram124_leftRows.map Grid.ofRows
theorem box27686_28_gram124_left_eq : splitChild? row27686Orientation.signs box27686_28_gram123_left 0 0 1 7 (-164053118406457) false = box27686_28_gram124_left := by decide +kernel

def box27686_28_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram123_left 0 0 1 7 (-164053118406457) true).map Grid.toRows)
def box27686_28_gram124_right : Option (Grid 12) := box27686_28_gram124_rightRows.map Grid.ofRows
theorem box27686_28_gram124_right_eq : splitChild? row27686Orientation.signs box27686_28_gram123_left 0 0 1 7 (-164053118406457) true = box27686_28_gram124_right := by decide +kernel

theorem box27686_28_gram166_run : box27686_28_gram122_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram122_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram122_right

def box27686_28_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram122_right 0 0 1 10 (164053118406456) false).map Grid.toRows)
def box27686_28_gram166_left : Option (Grid 12) := box27686_28_gram166_leftRows.map Grid.ofRows
theorem box27686_28_gram166_left_eq : splitChild? row27686Orientation.signs box27686_28_gram122_right 0 0 1 10 (164053118406456) false = box27686_28_gram166_left := by decide +kernel

def box27686_28_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram122_right 0 0 1 10 (164053118406456) true).map Grid.toRows)
def box27686_28_gram166_right : Option (Grid 12) := box27686_28_gram166_rightRows.map Grid.ofRows
theorem box27686_28_gram166_right_eq : splitChild? row27686Orientation.signs box27686_28_gram122_right 0 0 1 10 (164053118406456) true = box27686_28_gram166_right := by decide +kernel

theorem box27686_28_gram167_run : box27686_28_gram166_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram166_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram166_left

def box27686_28_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram166_left 0 0 1 7 (-160095395963729) false).map Grid.toRows)
def box27686_28_gram167_left : Option (Grid 12) := box27686_28_gram167_leftRows.map Grid.ofRows
theorem box27686_28_gram167_left_eq : splitChild? row27686Orientation.signs box27686_28_gram166_left 0 0 1 7 (-160095395963729) false = box27686_28_gram167_left := by decide +kernel

def box27686_28_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram166_left 0 0 1 7 (-160095395963729) true).map Grid.toRows)
def box27686_28_gram167_right : Option (Grid 12) := box27686_28_gram167_rightRows.map Grid.ofRows
theorem box27686_28_gram167_right_eq : splitChild? row27686Orientation.signs box27686_28_gram166_left 0 0 1 7 (-160095395963729) true = box27686_28_gram167_right := by decide +kernel

def box27686_28_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram167_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_28_gram169_run0 : Option (Grid 12) := box27686_28_gram169_run0Rows.map Grid.ofRows
theorem box27686_28_gram169_run0_eq : (box27686_28_gram167_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_28_gram169_run0 := by decide +kernel

theorem box27686_28_gram169_run : box27686_28_gram167_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_28_gram169_run0 :=
  box27686_28_gram169_run0_eq

def box27686_28_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram169_run0 0 0 3 7 (-2567969841817) false).map Grid.toRows)
def box27686_28_gram169_left : Option (Grid 12) := box27686_28_gram169_leftRows.map Grid.ofRows
theorem box27686_28_gram169_left_eq : splitChild? row27686Orientation.signs box27686_28_gram169_run0 0 0 3 7 (-2567969841817) false = box27686_28_gram169_left := by decide +kernel

def box27686_28_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram169_run0 0 0 3 7 (-2567969841817) true).map Grid.toRows)
def box27686_28_gram169_right : Option (Grid 12) := box27686_28_gram169_rightRows.map Grid.ofRows
theorem box27686_28_gram169_right_eq : splitChild? row27686Orientation.signs box27686_28_gram169_run0 0 0 3 7 (-2567969841817) true = box27686_28_gram169_right := by decide +kernel

theorem box27686_28_gram170_run : box27686_28_gram169_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram169_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram169_left

def box27686_28_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram169_left 0 0 1 10 (141507325715165) false).map Grid.toRows)
def box27686_28_gram170_left : Option (Grid 12) := box27686_28_gram170_leftRows.map Grid.ofRows
theorem box27686_28_gram170_left_eq : splitChild? row27686Orientation.signs box27686_28_gram169_left 0 0 1 10 (141507325715165) false = box27686_28_gram170_left := by decide +kernel

def box27686_28_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram169_left 0 0 1 10 (141507325715165) true).map Grid.toRows)
def box27686_28_gram170_right : Option (Grid 12) := box27686_28_gram170_rightRows.map Grid.ofRows
theorem box27686_28_gram170_right_eq : splitChild? row27686Orientation.signs box27686_28_gram169_left 0 0 1 10 (141507325715165) true = box27686_28_gram170_right := by decide +kernel

theorem box27686_28_gram297_run : box27686_28_gram33_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram33_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram33_right

def box27686_28_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram33_right 0 0 1 10 (118961533023874) false).map Grid.toRows)
def box27686_28_gram297_left : Option (Grid 12) := box27686_28_gram297_leftRows.map Grid.ofRows
theorem box27686_28_gram297_left_eq : splitChild? row27686Orientation.signs box27686_28_gram33_right 0 0 1 10 (118961533023874) false = box27686_28_gram297_left := by decide +kernel

def box27686_28_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram33_right 0 0 1 10 (118961533023874) true).map Grid.toRows)
def box27686_28_gram297_right : Option (Grid 12) := box27686_28_gram297_rightRows.map Grid.ofRows
theorem box27686_28_gram297_right_eq : splitChild? row27686Orientation.signs box27686_28_gram33_right 0 0 1 10 (118961533023874) true = box27686_28_gram297_right := by decide +kernel

theorem box27686_28_gram298_run : box27686_28_gram297_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram297_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram297_left

def box27686_28_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram297_left 0 0 3 7 (-26091600245245) false).map Grid.toRows)
def box27686_28_gram298_left : Option (Grid 12) := box27686_28_gram298_leftRows.map Grid.ofRows
theorem box27686_28_gram298_left_eq : splitChild? row27686Orientation.signs box27686_28_gram297_left 0 0 3 7 (-26091600245245) false = box27686_28_gram298_left := by decide +kernel

def box27686_28_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram297_left 0 0 3 7 (-26091600245245) true).map Grid.toRows)
def box27686_28_gram298_right : Option (Grid 12) := box27686_28_gram298_rightRows.map Grid.ofRows
theorem box27686_28_gram298_right_eq : splitChild? row27686Orientation.signs box27686_28_gram297_left 0 0 3 7 (-26091600245245) true = box27686_28_gram298_right := by decide +kernel

theorem box27686_28_gram299_run : box27686_28_gram298_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram298_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram298_left

def box27686_28_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram298_left 0 0 1 7 (-73869947641293) false).map Grid.toRows)
def box27686_28_gram299_left : Option (Grid 12) := box27686_28_gram299_leftRows.map Grid.ofRows
theorem box27686_28_gram299_left_eq : splitChild? row27686Orientation.signs box27686_28_gram298_left 0 0 1 7 (-73869947641293) false = box27686_28_gram299_left := by decide +kernel

def box27686_28_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram298_left 0 0 1 7 (-73869947641293) true).map Grid.toRows)
def box27686_28_gram299_right : Option (Grid 12) := box27686_28_gram299_rightRows.map Grid.ofRows
theorem box27686_28_gram299_right_eq : splitChild? row27686Orientation.signs box27686_28_gram298_left 0 0 1 7 (-73869947641293) true = box27686_28_gram299_right := by decide +kernel

def box27686_28_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram299_right.bind (run row27686Orientation.signs 5 0x21307032327087317031))).map Grid.toRows)
def box27686_28_gram343_run0 : Option (Grid 12) := box27686_28_gram343_run0Rows.map Grid.ofRows
theorem box27686_28_gram343_run0_eq : (box27686_28_gram299_right.bind (run row27686Orientation.signs 5 0x21307032327087317031)) = box27686_28_gram343_run0 := by decide +kernel

theorem box27686_28_gram343_run : box27686_28_gram299_right.bind (run row27686Orientation.signs 5 0x21307032327087317031) = box27686_28_gram343_run0 :=
  box27686_28_gram343_run0_eq

def box27686_28_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram343_run0 0 0 1 10 (73869947641292) false).map Grid.toRows)
def box27686_28_gram343_left : Option (Grid 12) := box27686_28_gram343_leftRows.map Grid.ofRows
theorem box27686_28_gram343_left_eq : splitChild? row27686Orientation.signs box27686_28_gram343_run0 0 0 1 10 (73869947641292) false = box27686_28_gram343_left := by decide +kernel

def box27686_28_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram343_run0 0 0 1 10 (73869947641292) true).map Grid.toRows)
def box27686_28_gram343_right : Option (Grid 12) := box27686_28_gram343_rightRows.map Grid.ofRows
theorem box27686_28_gram343_right_eq : splitChild? row27686Orientation.signs box27686_28_gram343_run0 0 0 1 10 (73869947641292) true = box27686_28_gram343_right := by decide +kernel

theorem box27686_28_gram351_run : box27686_28_gram343_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram343_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram343_right

def box27686_28_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram343_right 0 0 3 7 (-49615230648674) false).map Grid.toRows)
def box27686_28_gram351_left : Option (Grid 12) := box27686_28_gram351_leftRows.map Grid.ofRows
theorem box27686_28_gram351_left_eq : splitChild? row27686Orientation.signs box27686_28_gram343_right 0 0 3 7 (-49615230648674) false = box27686_28_gram351_left := by decide +kernel

def box27686_28_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram343_right 0 0 3 7 (-49615230648674) true).map Grid.toRows)
def box27686_28_gram351_right : Option (Grid 12) := box27686_28_gram351_rightRows.map Grid.ofRows
theorem box27686_28_gram351_right_eq : splitChild? row27686Orientation.signs box27686_28_gram343_right 0 0 3 7 (-49615230648674) true = box27686_28_gram351_right := by decide +kernel

def box27686_28_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram351_right.bind (run row27686Orientation.signs 32 0x2173437171327321213032102173732121303210217321303210217343724231732192302130321043a72173a471a371732121303210217371322130321021732130321021732130321021732130321021733270))).map Grid.toRows)
def box27686_28_gram353_run0 : Option (Grid 12) := box27686_28_gram353_run0Rows.map Grid.ofRows
theorem box27686_28_gram353_run0_eq : (box27686_28_gram351_right.bind (run row27686Orientation.signs 32 0x2173437171327321213032102173732121303210217321303210217343724231732192302130321043a72173a471a371732121303210217371322130321021732130321021732130321021732130321021733270)) = box27686_28_gram353_run0 := by decide +kernel

def box27686_28_gram353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram353_run0.bind (run row27686Orientation.signs 10 0x2173437171327321213032102173732121303210))).map Grid.toRows)
def box27686_28_gram353_run32 : Option (Grid 12) := box27686_28_gram353_run32Rows.map Grid.ofRows
theorem box27686_28_gram353_run32_eq : (box27686_28_gram353_run0.bind (run row27686Orientation.signs 10 0x2173437171327321213032102173732121303210)) = box27686_28_gram353_run32 := by decide +kernel

theorem box27686_28_gram353_run : box27686_28_gram351_right.bind (run row27686Orientation.signs 42 0x2173437171327321213032102173732121303210217321303210217343724231732192302130321043a72173a471a371732121303210217371322130321021732130321021732130321021732130321021733270) = box27686_28_gram353_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x2173437171327321213032102173732121303210217321303210217343724231732192302130321043a72173a471a371732121303210217371322130321021732130321021732130321021732130321021733270 box27686_28_gram353_run0_eq (box27686_28_gram353_run32_eq)

def box27686_28_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram353_run32 0 0 1 10 (96415740332583) false).map Grid.toRows)
def box27686_28_gram353_left : Option (Grid 12) := box27686_28_gram353_leftRows.map Grid.ofRows
theorem box27686_28_gram353_left_eq : splitChild? row27686Orientation.signs box27686_28_gram353_run32 0 0 1 10 (96415740332583) false = box27686_28_gram353_left := by decide +kernel

def box27686_28_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram353_run32 0 0 1 10 (96415740332583) true).map Grid.toRows)
def box27686_28_gram353_right : Option (Grid 12) := box27686_28_gram353_rightRows.map Grid.ofRows
theorem box27686_28_gram353_right_eq : splitChild? row27686Orientation.signs box27686_28_gram353_run32 0 0 1 10 (96415740332583) true = box27686_28_gram353_right := by decide +kernel

theorem box27686_28_gram368_run : box27686_28_gram298_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram298_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram298_right

def box27686_28_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram298_right 0 0 1 7 (-73869947641293) false).map Grid.toRows)
def box27686_28_gram368_left : Option (Grid 12) := box27686_28_gram368_leftRows.map Grid.ofRows
theorem box27686_28_gram368_left_eq : splitChild? row27686Orientation.signs box27686_28_gram298_right 0 0 1 7 (-73869947641293) false = box27686_28_gram368_left := by decide +kernel

def box27686_28_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram298_right 0 0 1 7 (-73869947641293) true).map Grid.toRows)
def box27686_28_gram368_right : Option (Grid 12) := box27686_28_gram368_rightRows.map Grid.ofRows
theorem box27686_28_gram368_right_eq : splitChild? row27686Orientation.signs box27686_28_gram298_right 0 0 1 7 (-73869947641293) true = box27686_28_gram368_right := by decide +kernel

theorem box27686_28_gram369_run : box27686_28_gram368_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram368_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram368_left

def box27686_28_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram368_left 0 0 1 10 (73869947641292) false).map Grid.toRows)
def box27686_28_gram369_left : Option (Grid 12) := box27686_28_gram369_leftRows.map Grid.ofRows
theorem box27686_28_gram369_left_eq : splitChild? row27686Orientation.signs box27686_28_gram368_left 0 0 1 10 (73869947641292) false = box27686_28_gram369_left := by decide +kernel

def box27686_28_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram368_left 0 0 1 10 (73869947641292) true).map Grid.toRows)
def box27686_28_gram369_right : Option (Grid 12) := box27686_28_gram369_rightRows.map Grid.ofRows
theorem box27686_28_gram369_right_eq : splitChild? row27686Orientation.signs box27686_28_gram368_left 0 0 1 10 (73869947641292) true = box27686_28_gram369_right := by decide +kernel

theorem box27686_28_gram391_run : box27686_28_gram369_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram369_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram369_right

def box27686_28_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram369_right 0 0 3 7 (-2567969841817) false).map Grid.toRows)
def box27686_28_gram391_left : Option (Grid 12) := box27686_28_gram391_leftRows.map Grid.ofRows
theorem box27686_28_gram391_left_eq : splitChild? row27686Orientation.signs box27686_28_gram369_right 0 0 3 7 (-2567969841817) false = box27686_28_gram391_left := by decide +kernel

def box27686_28_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram369_right 0 0 3 7 (-2567969841817) true).map Grid.toRows)
def box27686_28_gram391_right : Option (Grid 12) := box27686_28_gram391_rightRows.map Grid.ofRows
theorem box27686_28_gram391_right_eq : splitChild? row27686Orientation.signs box27686_28_gram369_right 0 0 3 7 (-2567969841817) true = box27686_28_gram391_right := by decide +kernel

theorem box27686_28_gram392_run : box27686_28_gram391_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram391_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram391_left

def box27686_28_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram391_left 0 0 1 7 (-96415740332584) false).map Grid.toRows)
def box27686_28_gram392_left : Option (Grid 12) := box27686_28_gram392_leftRows.map Grid.ofRows
theorem box27686_28_gram392_left_eq : splitChild? row27686Orientation.signs box27686_28_gram391_left 0 0 1 7 (-96415740332584) false = box27686_28_gram392_left := by decide +kernel

def box27686_28_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram391_left 0 0 1 7 (-96415740332584) true).map Grid.toRows)
def box27686_28_gram392_right : Option (Grid 12) := box27686_28_gram392_rightRows.map Grid.ofRows
theorem box27686_28_gram392_right_eq : splitChild? row27686Orientation.signs box27686_28_gram391_left 0 0 1 7 (-96415740332584) true = box27686_28_gram392_right := by decide +kernel

def box27686_28_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram392_right.bind (run row27686Orientation.signs 5 0x9230327087a3a3717031))).map Grid.toRows)
def box27686_28_gram404_run0 : Option (Grid 12) := box27686_28_gram404_run0Rows.map Grid.ofRows
theorem box27686_28_gram404_run0_eq : (box27686_28_gram392_right.bind (run row27686Orientation.signs 5 0x9230327087a3a3717031)) = box27686_28_gram404_run0 := by decide +kernel

theorem box27686_28_gram404_run : box27686_28_gram392_right.bind (run row27686Orientation.signs 5 0x9230327087a3a3717031) = box27686_28_gram404_run0 :=
  box27686_28_gram404_run0_eq

def box27686_28_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram404_run0 0 0 1 10 (96415740332583) false).map Grid.toRows)
def box27686_28_gram404_left : Option (Grid 12) := box27686_28_gram404_leftRows.map Grid.ofRows
theorem box27686_28_gram404_left_eq : splitChild? row27686Orientation.signs box27686_28_gram404_run0 0 0 1 10 (96415740332583) false = box27686_28_gram404_left := by decide +kernel

def box27686_28_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram404_run0 0 0 1 10 (96415740332583) true).map Grid.toRows)
def box27686_28_gram404_right : Option (Grid 12) := box27686_28_gram404_rightRows.map Grid.ofRows
theorem box27686_28_gram404_right_eq : splitChild? row27686Orientation.signs box27686_28_gram404_run0 0 0 1 10 (96415740332583) true = box27686_28_gram404_right := by decide +kernel

def box27686_28_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram368_right.bind (run row27686Orientation.signs 2 0x70327031))).map Grid.toRows)
def box27686_28_gram454_run0 : Option (Grid 12) := box27686_28_gram454_run0Rows.map Grid.ofRows
theorem box27686_28_gram454_run0_eq : (box27686_28_gram368_right.bind (run row27686Orientation.signs 2 0x70327031)) = box27686_28_gram454_run0 := by decide +kernel

theorem box27686_28_gram454_run : box27686_28_gram368_right.bind (run row27686Orientation.signs 2 0x70327031) = box27686_28_gram454_run0 :=
  box27686_28_gram454_run0_eq

def box27686_28_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram454_run0 0 0 1 10 (73869947641292) false).map Grid.toRows)
def box27686_28_gram454_left : Option (Grid 12) := box27686_28_gram454_leftRows.map Grid.ofRows
theorem box27686_28_gram454_left_eq : splitChild? row27686Orientation.signs box27686_28_gram454_run0 0 0 1 10 (73869947641292) false = box27686_28_gram454_left := by decide +kernel

def box27686_28_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram454_run0 0 0 1 10 (73869947641292) true).map Grid.toRows)
def box27686_28_gram454_right : Option (Grid 12) := box27686_28_gram454_rightRows.map Grid.ofRows
theorem box27686_28_gram454_right_eq : splitChild? row27686Orientation.signs box27686_28_gram454_run0 0 0 1 10 (73869947641292) true = box27686_28_gram454_right := by decide +kernel

theorem box27686_28_gram455_run : box27686_28_gram454_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram454_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram454_left

def box27686_28_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram454_left 0 0 3 7 (-2567969841817) false).map Grid.toRows)
def box27686_28_gram455_left : Option (Grid 12) := box27686_28_gram455_leftRows.map Grid.ofRows
theorem box27686_28_gram455_left_eq : splitChild? row27686Orientation.signs box27686_28_gram454_left 0 0 3 7 (-2567969841817) false = box27686_28_gram455_left := by decide +kernel

def box27686_28_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram454_left 0 0 3 7 (-2567969841817) true).map Grid.toRows)
def box27686_28_gram455_right : Option (Grid 12) := box27686_28_gram455_rightRows.map Grid.ofRows
theorem box27686_28_gram455_right_eq : splitChild? row27686Orientation.signs box27686_28_gram454_left 0 0 3 7 (-2567969841817) true = box27686_28_gram455_right := by decide +kernel

def box27686_28_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram455_right.bind (run row27686Orientation.signs 1 0x3270))).map Grid.toRows)
def box27686_28_gram469_run0 : Option (Grid 12) := box27686_28_gram469_run0Rows.map Grid.ofRows
theorem box27686_28_gram469_run0_eq : (box27686_28_gram455_right.bind (run row27686Orientation.signs 1 0x3270)) = box27686_28_gram469_run0 := by decide +kernel

theorem box27686_28_gram469_run : box27686_28_gram455_right.bind (run row27686Orientation.signs 1 0x3270) = box27686_28_gram469_run0 :=
  box27686_28_gram469_run0_eq

def box27686_28_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram469_run0 0 0 1 7 (-51324154950002) false).map Grid.toRows)
def box27686_28_gram469_left : Option (Grid 12) := box27686_28_gram469_leftRows.map Grid.ofRows
theorem box27686_28_gram469_left_eq : splitChild? row27686Orientation.signs box27686_28_gram469_run0 0 0 1 7 (-51324154950002) false = box27686_28_gram469_left := by decide +kernel

def box27686_28_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram469_run0 0 0 1 7 (-51324154950002) true).map Grid.toRows)
def box27686_28_gram469_right : Option (Grid 12) := box27686_28_gram469_rightRows.map Grid.ofRows
theorem box27686_28_gram469_right_eq : splitChild? row27686Orientation.signs box27686_28_gram469_run0 0 0 1 7 (-51324154950002) true = box27686_28_gram469_right := by decide +kernel

theorem box27686_28_gram486_run : box27686_28_gram454_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram454_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram454_right

def box27686_28_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram454_right 0 0 3 7 (-2567969841817) false).map Grid.toRows)
def box27686_28_gram486_left : Option (Grid 12) := box27686_28_gram486_leftRows.map Grid.ofRows
theorem box27686_28_gram486_left_eq : splitChild? row27686Orientation.signs box27686_28_gram454_right 0 0 3 7 (-2567969841817) false = box27686_28_gram486_left := by decide +kernel

def box27686_28_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram454_right 0 0 3 7 (-2567969841817) true).map Grid.toRows)
def box27686_28_gram486_right : Option (Grid 12) := box27686_28_gram486_rightRows.map Grid.ofRows
theorem box27686_28_gram486_right_eq : splitChild? row27686Orientation.signs box27686_28_gram454_right 0 0 3 7 (-2567969841817) true = box27686_28_gram486_right := by decide +kernel

def box27686_28_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram486_left.bind (run row27686Orientation.signs 6 0x213087a375a32173a3713270))).map Grid.toRows)
def box27686_28_gram487_run0 : Option (Grid 12) := box27686_28_gram487_run0Rows.map Grid.ofRows
theorem box27686_28_gram487_run0_eq : (box27686_28_gram486_left.bind (run row27686Orientation.signs 6 0x213087a375a32173a3713270)) = box27686_28_gram487_run0 := by decide +kernel

theorem box27686_28_gram487_run : box27686_28_gram486_left.bind (run row27686Orientation.signs 6 0x213087a375a32173a3713270) = box27686_28_gram487_run0 :=
  box27686_28_gram487_run0_eq

def box27686_28_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram487_run0 0 0 1 10 (96415740332583) false).map Grid.toRows)
def box27686_28_gram487_left : Option (Grid 12) := box27686_28_gram487_leftRows.map Grid.ofRows
theorem box27686_28_gram487_left_eq : splitChild? row27686Orientation.signs box27686_28_gram487_run0 0 0 1 10 (96415740332583) false = box27686_28_gram487_left := by decide +kernel

def box27686_28_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram487_run0 0 0 1 10 (96415740332583) true).map Grid.toRows)
def box27686_28_gram487_right : Option (Grid 12) := box27686_28_gram487_rightRows.map Grid.ofRows
theorem box27686_28_gram487_right_eq : splitChild? row27686Orientation.signs box27686_28_gram487_run0 0 0 1 10 (96415740332583) true = box27686_28_gram487_right := by decide +kernel

def box27686_28_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram487_right.bind (run row27686Orientation.signs 23 0x2130321021737132923021303210217375a121303210217321303210217321303210217321303210217321303210))).map Grid.toRows)
def box27686_28_gram497_run0 : Option (Grid 12) := box27686_28_gram497_run0Rows.map Grid.ofRows
theorem box27686_28_gram497_run0_eq : (box27686_28_gram487_right.bind (run row27686Orientation.signs 23 0x2130321021737132923021303210217375a121303210217321303210217321303210217321303210217321303210)) = box27686_28_gram497_run0 := by decide +kernel

theorem box27686_28_gram497_run : box27686_28_gram487_right.bind (run row27686Orientation.signs 23 0x2130321021737132923021303210217375a121303210217321303210217321303210217321303210217321303210) = box27686_28_gram497_run0 :=
  box27686_28_gram497_run0_eq

def box27686_28_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram497_run0 0 0 1 7 (-54767665973888) false).map Grid.toRows)
def box27686_28_gram497_left : Option (Grid 12) := box27686_28_gram497_leftRows.map Grid.ofRows
theorem box27686_28_gram497_left_eq : splitChild? row27686Orientation.signs box27686_28_gram497_run0 0 0 1 7 (-54767665973888) false = box27686_28_gram497_left := by decide +kernel

def box27686_28_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram497_run0 0 0 1 7 (-54767665973888) true).map Grid.toRows)
def box27686_28_gram497_right : Option (Grid 12) := box27686_28_gram497_rightRows.map Grid.ofRows
theorem box27686_28_gram497_right_eq : splitChild? row27686Orientation.signs box27686_28_gram497_run0 0 0 1 7 (-54767665973888) true = box27686_28_gram497_right := by decide +kernel

def box27686_28_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram486_right.bind (run row27686Orientation.signs 1 0x3270))).map Grid.toRows)
def box27686_28_gram516_run0 : Option (Grid 12) := box27686_28_gram516_run0Rows.map Grid.ofRows
theorem box27686_28_gram516_run0_eq : (box27686_28_gram486_right.bind (run row27686Orientation.signs 1 0x3270)) = box27686_28_gram516_run0 := by decide +kernel

theorem box27686_28_gram516_run : box27686_28_gram486_right.bind (run row27686Orientation.signs 1 0x3270) = box27686_28_gram516_run0 :=
  box27686_28_gram516_run0_eq

def box27686_28_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram516_run0 0 0 1 7 (-51324154950002) false).map Grid.toRows)
def box27686_28_gram516_left : Option (Grid 12) := box27686_28_gram516_leftRows.map Grid.ofRows
theorem box27686_28_gram516_left_eq : splitChild? row27686Orientation.signs box27686_28_gram516_run0 0 0 1 7 (-51324154950002) false = box27686_28_gram516_left := by decide +kernel

def box27686_28_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram516_run0 0 0 1 7 (-51324154950002) true).map Grid.toRows)
def box27686_28_gram516_right : Option (Grid 12) := box27686_28_gram516_rightRows.map Grid.ofRows
theorem box27686_28_gram516_right_eq : splitChild? row27686Orientation.signs box27686_28_gram516_run0 0 0 1 7 (-51324154950002) true = box27686_28_gram516_right := by decide +kernel

def box27686_28_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram516_left.bind (run row27686Orientation.signs 3 0x923087a3a371))).map Grid.toRows)
def box27686_28_gram517_run0 : Option (Grid 12) := box27686_28_gram517_run0Rows.map Grid.ofRows
theorem box27686_28_gram517_run0_eq : (box27686_28_gram516_left.bind (run row27686Orientation.signs 3 0x923087a3a371)) = box27686_28_gram517_run0 := by decide +kernel

theorem box27686_28_gram517_run : box27686_28_gram516_left.bind (run row27686Orientation.signs 3 0x923087a3a371) = box27686_28_gram517_run0 :=
  box27686_28_gram517_run0_eq

def box27686_28_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram517_run0 0 0 1 10 (96415740332583) false).map Grid.toRows)
def box27686_28_gram517_left : Option (Grid 12) := box27686_28_gram517_leftRows.map Grid.ofRows
theorem box27686_28_gram517_left_eq : splitChild? row27686Orientation.signs box27686_28_gram517_run0 0 0 1 10 (96415740332583) false = box27686_28_gram517_left := by decide +kernel

def box27686_28_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram517_run0 0 0 1 10 (96415740332583) true).map Grid.toRows)
def box27686_28_gram517_right : Option (Grid 12) := box27686_28_gram517_rightRows.map Grid.ofRows
theorem box27686_28_gram517_right_eq : splitChild? row27686Orientation.signs box27686_28_gram517_run0 0 0 1 10 (96415740332583) true = box27686_28_gram517_right := by decide +kernel

def box27686_28_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram517_right.bind (run row27686Orientation.signs 4 0xa94143a7a471a371))).map Grid.toRows)
def box27686_28_gram525_run0 : Option (Grid 12) := box27686_28_gram525_run0Rows.map Grid.ofRows
theorem box27686_28_gram525_run0_eq : (box27686_28_gram517_right.bind (run row27686Orientation.signs 4 0xa94143a7a471a371)) = box27686_28_gram525_run0 := by decide +kernel

theorem box27686_28_gram525_run : box27686_28_gram517_right.bind (run row27686Orientation.signs 4 0xa94143a7a471a371) = box27686_28_gram525_run0 :=
  box27686_28_gram525_run0_eq

def box27686_28_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram525_run0 0 0 3 7 (9193845359897) false).map Grid.toRows)
def box27686_28_gram525_left : Option (Grid 12) := box27686_28_gram525_leftRows.map Grid.ofRows
theorem box27686_28_gram525_left_eq : splitChild? row27686Orientation.signs box27686_28_gram525_run0 0 0 3 7 (9193845359897) false = box27686_28_gram525_left := by decide +kernel

def box27686_28_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram525_run0 0 0 3 7 (9193845359897) true).map Grid.toRows)
def box27686_28_gram525_right : Option (Grid 12) := box27686_28_gram525_rightRows.map Grid.ofRows
theorem box27686_28_gram525_right_eq : splitChild? row27686Orientation.signs box27686_28_gram525_run0 0 0 3 7 (9193845359897) true = box27686_28_gram525_right := by decide +kernel

theorem box27686_28_gram561_run : box27686_28_gram297_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram297_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram297_right

def box27686_28_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram297_right 0 0 3 7 (-26091600245245) false).map Grid.toRows)
def box27686_28_gram561_left : Option (Grid 12) := box27686_28_gram561_leftRows.map Grid.ofRows
theorem box27686_28_gram561_left_eq : splitChild? row27686Orientation.signs box27686_28_gram297_right 0 0 3 7 (-26091600245245) false = box27686_28_gram561_left := by decide +kernel

def box27686_28_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram297_right 0 0 3 7 (-26091600245245) true).map Grid.toRows)
def box27686_28_gram561_right : Option (Grid 12) := box27686_28_gram561_rightRows.map Grid.ofRows
theorem box27686_28_gram561_right_eq : splitChild? row27686Orientation.signs box27686_28_gram297_right 0 0 3 7 (-26091600245245) true = box27686_28_gram561_right := by decide +kernel

def box27686_28_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram561_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
def box27686_28_gram562_run0 : Option (Grid 12) := box27686_28_gram562_run0Rows.map Grid.ofRows
theorem box27686_28_gram562_run0_eq : (box27686_28_gram561_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_28_gram562_run0 := by decide +kernel

theorem box27686_28_gram562_run : box27686_28_gram561_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_28_gram562_run0 :=
  box27686_28_gram562_run0_eq

def box27686_28_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram562_run0 0 0 1 10 (158861076138487) false).map Grid.toRows)
def box27686_28_gram562_left : Option (Grid 12) := box27686_28_gram562_leftRows.map Grid.ofRows
theorem box27686_28_gram562_left_eq : splitChild? row27686Orientation.signs box27686_28_gram562_run0 0 0 1 10 (158861076138487) false = box27686_28_gram562_left := by decide +kernel

def box27686_28_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram562_run0 0 0 1 10 (158861076138487) true).map Grid.toRows)
def box27686_28_gram562_right : Option (Grid 12) := box27686_28_gram562_rightRows.map Grid.ofRows
theorem box27686_28_gram562_right_eq : splitChild? row27686Orientation.signs box27686_28_gram562_run0 0 0 1 10 (158861076138487) true = box27686_28_gram562_right := by decide +kernel

theorem box27686_28_gram563_run : box27686_28_gram562_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram562_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram562_left

def box27686_28_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram562_left 0 0 1 7 (-81911807900792) false).map Grid.toRows)
def box27686_28_gram563_left : Option (Grid 12) := box27686_28_gram563_leftRows.map Grid.ofRows
theorem box27686_28_gram563_left_eq : splitChild? row27686Orientation.signs box27686_28_gram562_left 0 0 1 7 (-81911807900792) false = box27686_28_gram563_left := by decide +kernel

def box27686_28_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram562_left 0 0 1 7 (-81911807900792) true).map Grid.toRows)
def box27686_28_gram563_right : Option (Grid 12) := box27686_28_gram563_rightRows.map Grid.ofRows
theorem box27686_28_gram563_right_eq : splitChild? row27686Orientation.signs box27686_28_gram562_left 0 0 1 7 (-81911807900792) true = box27686_28_gram563_right := by decide +kernel

def box27686_28_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram563_left.bind (run row27686Orientation.signs 5 0x9541437575a154a1a471))).map Grid.toRows)
def box27686_28_gram564_run0 : Option (Grid 12) := box27686_28_gram564_run0Rows.map Grid.ofRows
theorem box27686_28_gram564_run0_eq : (box27686_28_gram563_left.bind (run row27686Orientation.signs 5 0x9541437575a154a1a471)) = box27686_28_gram564_run0 := by decide +kernel

theorem box27686_28_gram564_run : box27686_28_gram563_left.bind (run row27686Orientation.signs 5 0x9541437575a154a1a471) = box27686_28_gram564_run0 :=
  box27686_28_gram564_run0_eq

def box27686_28_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram564_run0 0 0 1 10 (138911304581180) false).map Grid.toRows)
def box27686_28_gram564_left : Option (Grid 12) := box27686_28_gram564_leftRows.map Grid.ofRows
theorem box27686_28_gram564_left_eq : splitChild? row27686Orientation.signs box27686_28_gram564_run0 0 0 1 10 (138911304581180) false = box27686_28_gram564_left := by decide +kernel

def box27686_28_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram564_run0 0 0 1 10 (138911304581180) true).map Grid.toRows)
def box27686_28_gram564_right : Option (Grid 12) := box27686_28_gram564_rightRows.map Grid.ofRows
theorem box27686_28_gram564_right_eq : splitChild? row27686Orientation.signs box27686_28_gram564_run0 0 0 1 10 (138911304581180) true = box27686_28_gram564_right := by decide +kernel

theorem box27686_28_gram619_run : box27686_28_gram561_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram561_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram561_right

def box27686_28_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram561_right 0 0 1 7 (-73869947641293) false).map Grid.toRows)
def box27686_28_gram619_left : Option (Grid 12) := box27686_28_gram619_leftRows.map Grid.ofRows
theorem box27686_28_gram619_left_eq : splitChild? row27686Orientation.signs box27686_28_gram561_right 0 0 1 7 (-73869947641293) false = box27686_28_gram619_left := by decide +kernel

def box27686_28_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram561_right 0 0 1 7 (-73869947641293) true).map Grid.toRows)
def box27686_28_gram619_right : Option (Grid 12) := box27686_28_gram619_rightRows.map Grid.ofRows
theorem box27686_28_gram619_right_eq : splitChild? row27686Orientation.signs box27686_28_gram561_right 0 0 1 7 (-73869947641293) true = box27686_28_gram619_right := by decide +kernel

theorem box27686_28_gram620_run : box27686_28_gram619_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram619_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram619_left

def box27686_28_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram619_left 0 0 1 10 (162995845678468) false).map Grid.toRows)
def box27686_28_gram620_left : Option (Grid 12) := box27686_28_gram620_leftRows.map Grid.ofRows
theorem box27686_28_gram620_left_eq : splitChild? row27686Orientation.signs box27686_28_gram619_left 0 0 1 10 (162995845678468) false = box27686_28_gram620_left := by decide +kernel

def box27686_28_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram619_left 0 0 1 10 (162995845678468) true).map Grid.toRows)
def box27686_28_gram620_right : Option (Grid 12) := box27686_28_gram620_rightRows.map Grid.ofRows
theorem box27686_28_gram620_right_eq : splitChild? row27686Orientation.signs box27686_28_gram619_left 0 0 1 10 (162995845678468) true = box27686_28_gram620_right := by decide +kernel

def box27686_28_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram620_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_28_gram621_run0 : Option (Grid 12) := box27686_28_gram621_run0Rows.map Grid.ofRows
theorem box27686_28_gram621_run0_eq : (box27686_28_gram620_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_28_gram621_run0 := by decide +kernel

theorem box27686_28_gram621_run : box27686_28_gram620_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_28_gram621_run0 :=
  box27686_28_gram621_run0_eq

def box27686_28_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram621_run0 0 0 3 7 (-2567969841817) false).map Grid.toRows)
def box27686_28_gram621_left : Option (Grid 12) := box27686_28_gram621_leftRows.map Grid.ofRows
theorem box27686_28_gram621_left_eq : splitChild? row27686Orientation.signs box27686_28_gram621_run0 0 0 3 7 (-2567969841817) false = box27686_28_gram621_left := by decide +kernel

def box27686_28_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram621_run0 0 0 3 7 (-2567969841817) true).map Grid.toRows)
def box27686_28_gram621_right : Option (Grid 12) := box27686_28_gram621_rightRows.map Grid.ofRows
theorem box27686_28_gram621_right_eq : splitChild? row27686Orientation.signs box27686_28_gram621_run0 0 0 3 7 (-2567969841817) true = box27686_28_gram621_right := by decide +kernel

def box27686_28_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram621_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
def box27686_28_gram622_run0 : Option (Grid 12) := box27686_28_gram622_run0Rows.map Grid.ofRows
theorem box27686_28_gram622_run0_eq : (box27686_28_gram621_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_28_gram622_run0 := by decide +kernel

theorem box27686_28_gram622_run : box27686_28_gram621_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_28_gram622_run0 :=
  box27686_28_gram622_run0_eq

def box27686_28_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram622_run0 0 0 1 7 (-96415740332584) false).map Grid.toRows)
def box27686_28_gram622_left : Option (Grid 12) := box27686_28_gram622_leftRows.map Grid.ofRows
theorem box27686_28_gram622_left_eq : splitChild? row27686Orientation.signs box27686_28_gram622_run0 0 0 1 7 (-96415740332584) false = box27686_28_gram622_left := by decide +kernel

def box27686_28_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram622_run0 0 0 1 7 (-96415740332584) true).map Grid.toRows)
def box27686_28_gram622_right : Option (Grid 12) := box27686_28_gram622_rightRows.map Grid.ofRows
theorem box27686_28_gram622_right_eq : splitChild? row27686Orientation.signs box27686_28_gram622_run0 0 0 1 7 (-96415740332584) true = box27686_28_gram622_right := by decide +kernel

def box27686_28_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram622_left.bind (run row27686Orientation.signs 11 0x9140a9419541403192309143437132704375a4715471))).map Grid.toRows)
def box27686_28_gram623_run0 : Option (Grid 12) := box27686_28_gram623_run0Rows.map Grid.ofRows
theorem box27686_28_gram623_run0_eq : (box27686_28_gram622_left.bind (run row27686Orientation.signs 11 0x9140a9419541403192309143437132704375a4715471)) = box27686_28_gram623_run0 := by decide +kernel

theorem box27686_28_gram623_run : box27686_28_gram622_left.bind (run row27686Orientation.signs 11 0x9140a9419541403192309143437132704375a4715471) = box27686_28_gram623_run0 :=
  box27686_28_gram623_run0_eq

def box27686_28_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram623_run0 0 0 1 10 (140978689351171) false).map Grid.toRows)
def box27686_28_gram623_left : Option (Grid 12) := box27686_28_gram623_leftRows.map Grid.ofRows
theorem box27686_28_gram623_left_eq : splitChild? row27686Orientation.signs box27686_28_gram623_run0 0 0 1 10 (140978689351171) false = box27686_28_gram623_left := by decide +kernel

def box27686_28_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram623_run0 0 0 1 10 (140978689351171) true).map Grid.toRows)
def box27686_28_gram623_right : Option (Grid 12) := box27686_28_gram623_rightRows.map Grid.ofRows
theorem box27686_28_gram623_right_eq : splitChild? row27686Orientation.signs box27686_28_gram623_run0 0 0 1 10 (140978689351171) true = box27686_28_gram623_right := by decide +kernel

theorem box27686_28_gram624_run : box27686_28_gram623_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram623_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram623_left

def box27686_28_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram623_left 0 0 3 7 (-14329785043531) false).map Grid.toRows)
def box27686_28_gram624_left : Option (Grid 12) := box27686_28_gram624_leftRows.map Grid.ofRows
theorem box27686_28_gram624_left_eq : splitChild? row27686Orientation.signs box27686_28_gram623_left 0 0 3 7 (-14329785043531) false = box27686_28_gram624_left := by decide +kernel

def box27686_28_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram623_left 0 0 3 7 (-14329785043531) true).map Grid.toRows)
def box27686_28_gram624_right : Option (Grid 12) := box27686_28_gram624_rightRows.map Grid.ofRows
theorem box27686_28_gram624_right_eq : splitChild? row27686Orientation.signs box27686_28_gram623_left 0 0 3 7 (-14329785043531) true = box27686_28_gram624_right := by decide +kernel

def box27686_28_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram623_right.bind (run row27686Orientation.signs 2 0x87a1a371))).map Grid.toRows)
def box27686_28_gram661_run0 : Option (Grid 12) := box27686_28_gram661_run0Rows.map Grid.ofRows
theorem box27686_28_gram661_run0_eq : (box27686_28_gram623_right.bind (run row27686Orientation.signs 2 0x87a1a371)) = box27686_28_gram661_run0 := by decide +kernel

theorem box27686_28_gram661_run : box27686_28_gram623_right.bind (run row27686Orientation.signs 2 0x87a1a371) = box27686_28_gram661_run0 :=
  box27686_28_gram661_run0_eq

def box27686_28_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram661_run0 0 0 3 7 (-14329785043531) false).map Grid.toRows)
def box27686_28_gram661_left : Option (Grid 12) := box27686_28_gram661_leftRows.map Grid.ofRows
theorem box27686_28_gram661_left_eq : splitChild? row27686Orientation.signs box27686_28_gram661_run0 0 0 3 7 (-14329785043531) false = box27686_28_gram661_left := by decide +kernel

def box27686_28_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram661_run0 0 0 3 7 (-14329785043531) true).map Grid.toRows)
def box27686_28_gram661_right : Option (Grid 12) := box27686_28_gram661_rightRows.map Grid.ofRows
theorem box27686_28_gram661_right_eq : splitChild? row27686Orientation.signs box27686_28_gram661_run0 0 0 3 7 (-14329785043531) true = box27686_28_gram661_right := by decide +kernel

def box27686_28_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram622_right.bind (run row27686Orientation.signs 7 0xa95392309541327043755471a371))).map Grid.toRows)
def box27686_28_gram698_run0 : Option (Grid 12) := box27686_28_gram698_run0Rows.map Grid.ofRows
theorem box27686_28_gram698_run0_eq : (box27686_28_gram622_right.bind (run row27686Orientation.signs 7 0xa95392309541327043755471a371)) = box27686_28_gram698_run0 := by decide +kernel

theorem box27686_28_gram698_run : box27686_28_gram622_right.bind (run row27686Orientation.signs 7 0xa95392309541327043755471a371) = box27686_28_gram698_run0 :=
  box27686_28_gram698_run0_eq

def box27686_28_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram698_run0 0 0 1 10 (140978689351171) false).map Grid.toRows)
def box27686_28_gram698_left : Option (Grid 12) := box27686_28_gram698_leftRows.map Grid.ofRows
theorem box27686_28_gram698_left_eq : splitChild? row27686Orientation.signs box27686_28_gram698_run0 0 0 1 10 (140978689351171) false = box27686_28_gram698_left := by decide +kernel

def box27686_28_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram698_run0 0 0 1 10 (140978689351171) true).map Grid.toRows)
def box27686_28_gram698_right : Option (Grid 12) := box27686_28_gram698_rightRows.map Grid.ofRows
theorem box27686_28_gram698_right_eq : splitChild? row27686Orientation.signs box27686_28_gram698_run0 0 0 1 10 (140978689351171) true = box27686_28_gram698_right := by decide +kernel

def box27686_28_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram698_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_28_gram699_run0 : Option (Grid 12) := box27686_28_gram699_run0Rows.map Grid.ofRows
theorem box27686_28_gram699_run0_eq : (box27686_28_gram698_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_28_gram699_run0 := by decide +kernel

theorem box27686_28_gram699_run : box27686_28_gram698_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_28_gram699_run0 :=
  box27686_28_gram699_run0_eq

def box27686_28_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram699_run0 0 0 3 7 (-14329785043531) false).map Grid.toRows)
def box27686_28_gram699_left : Option (Grid 12) := box27686_28_gram699_leftRows.map Grid.ofRows
theorem box27686_28_gram699_left_eq : splitChild? row27686Orientation.signs box27686_28_gram699_run0 0 0 3 7 (-14329785043531) false = box27686_28_gram699_left := by decide +kernel

def box27686_28_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram699_run0 0 0 3 7 (-14329785043531) true).map Grid.toRows)
def box27686_28_gram699_right : Option (Grid 12) := box27686_28_gram699_rightRows.map Grid.ofRows
theorem box27686_28_gram699_right_eq : splitChild? row27686Orientation.signs box27686_28_gram699_run0 0 0 3 7 (-14329785043531) true = box27686_28_gram699_right := by decide +kernel

def box27686_28_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram699_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
def box27686_28_gram700_run0 : Option (Grid 12) := box27686_28_gram700_run0Rows.map Grid.ofRows
theorem box27686_28_gram700_run0_eq : (box27686_28_gram699_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_28_gram700_run0 := by decide +kernel

theorem box27686_28_gram700_run : box27686_28_gram699_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_28_gram700_run0 :=
  box27686_28_gram700_run0_eq

def box27686_28_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram700_run0 0 0 1 7 (-85142843986939) false).map Grid.toRows)
def box27686_28_gram700_left : Option (Grid 12) := box27686_28_gram700_leftRows.map Grid.ofRows
theorem box27686_28_gram700_left_eq : splitChild? row27686Orientation.signs box27686_28_gram700_run0 0 0 1 7 (-85142843986939) false = box27686_28_gram700_left := by decide +kernel

def box27686_28_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram700_run0 0 0 1 7 (-85142843986939) true).map Grid.toRows)
def box27686_28_gram700_right : Option (Grid 12) := box27686_28_gram700_rightRows.map Grid.ofRows
theorem box27686_28_gram700_right_eq : splitChild? row27686Orientation.signs box27686_28_gram700_run0 0 0 1 7 (-85142843986939) true = box27686_28_gram700_right := by decide +kernel

theorem box27686_28_gram729_run : box27686_28_gram699_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram699_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram699_right

def box27686_28_gram729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram699_right 0 0 1 7 (-85142843986939) false).map Grid.toRows)
def box27686_28_gram729_left : Option (Grid 12) := box27686_28_gram729_leftRows.map Grid.ofRows
theorem box27686_28_gram729_left_eq : splitChild? row27686Orientation.signs box27686_28_gram699_right 0 0 1 7 (-85142843986939) false = box27686_28_gram729_left := by decide +kernel

def box27686_28_gram729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram699_right 0 0 1 7 (-85142843986939) true).map Grid.toRows)
def box27686_28_gram729_right : Option (Grid 12) := box27686_28_gram729_rightRows.map Grid.ofRows
theorem box27686_28_gram729_right_eq : splitChild? row27686Orientation.signs box27686_28_gram699_right 0 0 1 7 (-85142843986939) true = box27686_28_gram729_right := by decide +kernel

def box27686_28_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram698_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_28_gram756_run0 : Option (Grid 12) := box27686_28_gram756_run0Rows.map Grid.ofRows
theorem box27686_28_gram756_run0_eq : (box27686_28_gram698_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_28_gram756_run0 := by decide +kernel

theorem box27686_28_gram756_run : box27686_28_gram698_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_28_gram756_run0 :=
  box27686_28_gram756_run0_eq

def box27686_28_gram756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram756_run0 0 0 3 7 (-14329785043531) false).map Grid.toRows)
def box27686_28_gram756_left : Option (Grid 12) := box27686_28_gram756_leftRows.map Grid.ofRows
theorem box27686_28_gram756_left_eq : splitChild? row27686Orientation.signs box27686_28_gram756_run0 0 0 3 7 (-14329785043531) false = box27686_28_gram756_left := by decide +kernel

def box27686_28_gram756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram756_run0 0 0 3 7 (-14329785043531) true).map Grid.toRows)
def box27686_28_gram756_right : Option (Grid 12) := box27686_28_gram756_rightRows.map Grid.ofRows
theorem box27686_28_gram756_right_eq : splitChild? row27686Orientation.signs box27686_28_gram756_run0 0 0 3 7 (-14329785043531) true = box27686_28_gram756_right := by decide +kernel

theorem box27686_28_gram779_run : box27686_28_gram621_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram621_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram621_right

def box27686_28_gram779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram621_right 0 0 1 7 (-96415740332584) false).map Grid.toRows)
def box27686_28_gram779_left : Option (Grid 12) := box27686_28_gram779_leftRows.map Grid.ofRows
theorem box27686_28_gram779_left_eq : splitChild? row27686Orientation.signs box27686_28_gram621_right 0 0 1 7 (-96415740332584) false = box27686_28_gram779_left := by decide +kernel

def box27686_28_gram779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram621_right 0 0 1 7 (-96415740332584) true).map Grid.toRows)
def box27686_28_gram779_right : Option (Grid 12) := box27686_28_gram779_rightRows.map Grid.ofRows
theorem box27686_28_gram779_right_eq : splitChild? row27686Orientation.signs box27686_28_gram621_right 0 0 1 7 (-96415740332584) true = box27686_28_gram779_right := by decide +kernel

def box27686_28_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram779_left.bind (run row27686Orientation.signs 3 0x4375a4715471))).map Grid.toRows)
def box27686_28_gram780_run0 : Option (Grid 12) := box27686_28_gram780_run0Rows.map Grid.ofRows
theorem box27686_28_gram780_run0_eq : (box27686_28_gram779_left.bind (run row27686Orientation.signs 3 0x4375a4715471)) = box27686_28_gram780_run0 := by decide +kernel

theorem box27686_28_gram780_run : box27686_28_gram779_left.bind (run row27686Orientation.signs 3 0x4375a4715471) = box27686_28_gram780_run0 :=
  box27686_28_gram780_run0_eq

def box27686_28_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram780_run0 0 0 1 10 (140978689351171) false).map Grid.toRows)
def box27686_28_gram780_left : Option (Grid 12) := box27686_28_gram780_leftRows.map Grid.ofRows
theorem box27686_28_gram780_left_eq : splitChild? row27686Orientation.signs box27686_28_gram780_run0 0 0 1 10 (140978689351171) false = box27686_28_gram780_left := by decide +kernel

def box27686_28_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram780_run0 0 0 1 10 (140978689351171) true).map Grid.toRows)
def box27686_28_gram780_right : Option (Grid 12) := box27686_28_gram780_rightRows.map Grid.ofRows
theorem box27686_28_gram780_right_eq : splitChild? row27686Orientation.signs box27686_28_gram780_run0 0 0 1 10 (140978689351171) true = box27686_28_gram780_right := by decide +kernel

def box27686_28_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram780_right.bind (run row27686Orientation.signs 1 0x9541))).map Grid.toRows)
def box27686_28_gram804_run0 : Option (Grid 12) := box27686_28_gram804_run0Rows.map Grid.ofRows
theorem box27686_28_gram804_run0_eq : (box27686_28_gram780_right.bind (run row27686Orientation.signs 1 0x9541)) = box27686_28_gram804_run0 := by decide +kernel

theorem box27686_28_gram804_run : box27686_28_gram780_right.bind (run row27686Orientation.signs 1 0x9541) = box27686_28_gram804_run0 :=
  box27686_28_gram804_run0_eq

def box27686_28_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram804_run0 0 0 3 7 (9193845359897) false).map Grid.toRows)
def box27686_28_gram804_left : Option (Grid 12) := box27686_28_gram804_leftRows.map Grid.ofRows
theorem box27686_28_gram804_left_eq : splitChild? row27686Orientation.signs box27686_28_gram804_run0 0 0 3 7 (9193845359897) false = box27686_28_gram804_left := by decide +kernel

def box27686_28_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram804_run0 0 0 3 7 (9193845359897) true).map Grid.toRows)
def box27686_28_gram804_right : Option (Grid 12) := box27686_28_gram804_rightRows.map Grid.ofRows
theorem box27686_28_gram804_right_eq : splitChild? row27686Orientation.signs box27686_28_gram804_run0 0 0 3 7 (9193845359897) true = box27686_28_gram804_right := by decide +kernel

def box27686_28_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram779_right.bind (run row27686Orientation.signs 5 0x9230327043a7a471a371))).map Grid.toRows)
def box27686_28_gram843_run0 : Option (Grid 12) := box27686_28_gram843_run0Rows.map Grid.ofRows
theorem box27686_28_gram843_run0_eq : (box27686_28_gram779_right.bind (run row27686Orientation.signs 5 0x9230327043a7a471a371)) = box27686_28_gram843_run0 := by decide +kernel

theorem box27686_28_gram843_run : box27686_28_gram779_right.bind (run row27686Orientation.signs 5 0x9230327043a7a471a371) = box27686_28_gram843_run0 :=
  box27686_28_gram843_run0_eq

def box27686_28_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram843_run0 0 0 1 10 (140978689351171) false).map Grid.toRows)
def box27686_28_gram843_left : Option (Grid 12) := box27686_28_gram843_leftRows.map Grid.ofRows
theorem box27686_28_gram843_left_eq : splitChild? row27686Orientation.signs box27686_28_gram843_run0 0 0 1 10 (140978689351171) false = box27686_28_gram843_left := by decide +kernel

def box27686_28_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram843_run0 0 0 1 10 (140978689351171) true).map Grid.toRows)
def box27686_28_gram843_right : Option (Grid 12) := box27686_28_gram843_rightRows.map Grid.ofRows
theorem box27686_28_gram843_right_eq : splitChild? row27686Orientation.signs box27686_28_gram843_run0 0 0 1 10 (140978689351171) true = box27686_28_gram843_right := by decide +kernel

def box27686_28_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram843_left.bind (run row27686Orientation.signs 3 0x954154a1a941))).map Grid.toRows)
def box27686_28_gram844_run0 : Option (Grid 12) := box27686_28_gram844_run0Rows.map Grid.ofRows
theorem box27686_28_gram844_run0_eq : (box27686_28_gram843_left.bind (run row27686Orientation.signs 3 0x954154a1a941)) = box27686_28_gram844_run0 := by decide +kernel

theorem box27686_28_gram844_run : box27686_28_gram843_left.bind (run row27686Orientation.signs 3 0x954154a1a941) = box27686_28_gram844_run0 :=
  box27686_28_gram844_run0_eq

def box27686_28_gram844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram844_run0 0 0 3 7 (9193845359897) false).map Grid.toRows)
def box27686_28_gram844_left : Option (Grid 12) := box27686_28_gram844_leftRows.map Grid.ofRows
theorem box27686_28_gram844_left_eq : splitChild? row27686Orientation.signs box27686_28_gram844_run0 0 0 3 7 (9193845359897) false = box27686_28_gram844_left := by decide +kernel

def box27686_28_gram844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram844_run0 0 0 3 7 (9193845359897) true).map Grid.toRows)
def box27686_28_gram844_right : Option (Grid 12) := box27686_28_gram844_rightRows.map Grid.ofRows
theorem box27686_28_gram844_right_eq : splitChild? row27686Orientation.signs box27686_28_gram844_run0 0 0 3 7 (9193845359897) true = box27686_28_gram844_right := by decide +kernel

theorem box27686_28_gram845_run : box27686_28_gram844_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram844_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram844_left

def box27686_28_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram844_left 0 0 1 7 (-85142843986939) false).map Grid.toRows)
def box27686_28_gram845_left : Option (Grid 12) := box27686_28_gram845_leftRows.map Grid.ofRows
theorem box27686_28_gram845_left_eq : splitChild? row27686Orientation.signs box27686_28_gram844_left 0 0 1 7 (-85142843986939) false = box27686_28_gram845_left := by decide +kernel

def box27686_28_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram844_left 0 0 1 7 (-85142843986939) true).map Grid.toRows)
def box27686_28_gram845_right : Option (Grid 12) := box27686_28_gram845_rightRows.map Grid.ofRows
theorem box27686_28_gram845_right_eq : splitChild? row27686Orientation.signs box27686_28_gram844_left 0 0 1 7 (-85142843986939) true = box27686_28_gram845_right := by decide +kernel

def box27686_28_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram843_right.bind (run row27686Orientation.signs 4 0x954154a1a471a931))).map Grid.toRows)
def box27686_28_gram885_run0 : Option (Grid 12) := box27686_28_gram885_run0Rows.map Grid.ofRows
theorem box27686_28_gram885_run0_eq : (box27686_28_gram843_right.bind (run row27686Orientation.signs 4 0x954154a1a471a931)) = box27686_28_gram885_run0 := by decide +kernel

theorem box27686_28_gram885_run : box27686_28_gram843_right.bind (run row27686Orientation.signs 4 0x954154a1a471a931) = box27686_28_gram885_run0 :=
  box27686_28_gram885_run0_eq

def box27686_28_gram885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram885_run0 0 0 3 7 (9193845359897) false).map Grid.toRows)
def box27686_28_gram885_left : Option (Grid 12) := box27686_28_gram885_leftRows.map Grid.ofRows
theorem box27686_28_gram885_left_eq : splitChild? row27686Orientation.signs box27686_28_gram885_run0 0 0 3 7 (9193845359897) false = box27686_28_gram885_left := by decide +kernel

def box27686_28_gram885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram885_run0 0 0 3 7 (9193845359897) true).map Grid.toRows)
def box27686_28_gram885_right : Option (Grid 12) := box27686_28_gram885_rightRows.map Grid.ofRows
theorem box27686_28_gram885_right_eq : splitChild? row27686Orientation.signs box27686_28_gram885_run0 0 0 3 7 (9193845359897) true = box27686_28_gram885_right := by decide +kernel

def box27686_28_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram619_right.bind (run row27686Orientation.signs 3 0x7032a1737031))).map Grid.toRows)
def box27686_28_gram925_run0 : Option (Grid 12) := box27686_28_gram925_run0Rows.map Grid.ofRows
theorem box27686_28_gram925_run0_eq : (box27686_28_gram619_right.bind (run row27686Orientation.signs 3 0x7032a1737031)) = box27686_28_gram925_run0 := by decide +kernel

theorem box27686_28_gram925_run : box27686_28_gram619_right.bind (run row27686Orientation.signs 3 0x7032a1737031) = box27686_28_gram925_run0 :=
  box27686_28_gram925_run0_eq

def box27686_28_gram925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram925_run0 0 0 1 10 (147211121528833) false).map Grid.toRows)
def box27686_28_gram925_left : Option (Grid 12) := box27686_28_gram925_leftRows.map Grid.ofRows
theorem box27686_28_gram925_left_eq : splitChild? row27686Orientation.signs box27686_28_gram925_run0 0 0 1 10 (147211121528833) false = box27686_28_gram925_left := by decide +kernel

def box27686_28_gram925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram925_run0 0 0 1 10 (147211121528833) true).map Grid.toRows)
def box27686_28_gram925_right : Option (Grid 12) := box27686_28_gram925_rightRows.map Grid.ofRows
theorem box27686_28_gram925_right_eq : splitChild? row27686Orientation.signs box27686_28_gram925_run0 0 0 1 10 (147211121528833) true = box27686_28_gram925_right := by decide +kernel

theorem box27686_28_gram926_run : box27686_28_gram925_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram925_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram925_left

def box27686_28_gram926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram925_left 0 0 3 7 (-2567969841817) false).map Grid.toRows)
def box27686_28_gram926_left : Option (Grid 12) := box27686_28_gram926_leftRows.map Grid.ofRows
theorem box27686_28_gram926_left_eq : splitChild? row27686Orientation.signs box27686_28_gram925_left 0 0 3 7 (-2567969841817) false = box27686_28_gram926_left := by decide +kernel

def box27686_28_gram926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram925_left 0 0 3 7 (-2567969841817) true).map Grid.toRows)
def box27686_28_gram926_right : Option (Grid 12) := box27686_28_gram926_rightRows.map Grid.ofRows
theorem box27686_28_gram926_right_eq : splitChild? row27686Orientation.signs box27686_28_gram925_left 0 0 3 7 (-2567969841817) true = box27686_28_gram926_right := by decide +kernel

def box27686_28_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram926_left.bind (run row27686Orientation.signs 18 0x2130321043a7217375a1a4712130321021733210217321303210213075a32173a3713270))).map Grid.toRows)
def box27686_28_gram927_run0 : Option (Grid 12) := box27686_28_gram927_run0Rows.map Grid.ofRows
theorem box27686_28_gram927_run0_eq : (box27686_28_gram926_left.bind (run row27686Orientation.signs 18 0x2130321043a7217375a1a4712130321021733210217321303210213075a32173a3713270)) = box27686_28_gram927_run0 := by decide +kernel

theorem box27686_28_gram927_run : box27686_28_gram926_left.bind (run row27686Orientation.signs 18 0x2130321043a7217375a1a4712130321021733210217321303210213075a32173a3713270) = box27686_28_gram927_run0 :=
  box27686_28_gram927_run0_eq

def box27686_28_gram927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram927_run0 0 0 1 7 (-54765961369408) false).map Grid.toRows)
def box27686_28_gram927_left : Option (Grid 12) := box27686_28_gram927_leftRows.map Grid.ofRows
theorem box27686_28_gram927_left_eq : splitChild? row27686Orientation.signs box27686_28_gram927_run0 0 0 1 7 (-54765961369408) false = box27686_28_gram927_left := by decide +kernel

def box27686_28_gram927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram927_run0 0 0 1 7 (-54765961369408) true).map Grid.toRows)
def box27686_28_gram927_right : Option (Grid 12) := box27686_28_gram927_rightRows.map Grid.ofRows
theorem box27686_28_gram927_right_eq : splitChild? row27686Orientation.signs box27686_28_gram927_run0 0 0 1 7 (-54765961369408) true = box27686_28_gram927_right := by decide +kernel

def box27686_28_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram927_left.bind (run row27686Orientation.signs 23 0x21303210217321303210217321303210213063203210217340313210a9742173a073437197317031923021303210))).map Grid.toRows)
def box27686_28_gram928_run0 : Option (Grid 12) := box27686_28_gram928_run0Rows.map Grid.ofRows
theorem box27686_28_gram928_run0_eq : (box27686_28_gram927_left.bind (run row27686Orientation.signs 23 0x21303210217321303210217321303210213063203210217340313210a9742173a073437197317031923021303210)) = box27686_28_gram928_run0 := by decide +kernel

theorem box27686_28_gram928_run : box27686_28_gram927_left.bind (run row27686Orientation.signs 23 0x21303210217321303210217321303210213063203210217340313210a9742173a073437197317031923021303210) = box27686_28_gram928_run0 :=
  box27686_28_gram928_run0_eq

def box27686_28_gram928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram928_run0 0 0 1 10 (133086327276353) false).map Grid.toRows)
def box27686_28_gram928_left : Option (Grid 12) := box27686_28_gram928_leftRows.map Grid.ofRows
theorem box27686_28_gram928_left_eq : splitChild? row27686Orientation.signs box27686_28_gram928_run0 0 0 1 10 (133086327276353) false = box27686_28_gram928_left := by decide +kernel

def box27686_28_gram928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram928_run0 0 0 1 10 (133086327276353) true).map Grid.toRows)
def box27686_28_gram928_right : Option (Grid 12) := box27686_28_gram928_rightRows.map Grid.ofRows
theorem box27686_28_gram928_right_eq : splitChild? row27686Orientation.signs box27686_28_gram928_run0 0 0 1 10 (133086327276353) true = box27686_28_gram928_right := by decide +kernel

def box27686_28_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram928_left.bind (run row27686Orientation.signs 2 0x537175a1))).map Grid.toRows)
def box27686_28_gram929_run0 : Option (Grid 12) := box27686_28_gram929_run0Rows.map Grid.ofRows
theorem box27686_28_gram929_run0_eq : (box27686_28_gram928_left.bind (run row27686Orientation.signs 2 0x537175a1)) = box27686_28_gram929_run0 := by decide +kernel

theorem box27686_28_gram929_run : box27686_28_gram928_left.bind (run row27686Orientation.signs 2 0x537175a1) = box27686_28_gram929_run0 :=
  box27686_28_gram929_run0_eq

def box27686_28_gram929_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram929_run0 0 0 3 7 (-14329785043531) false).map Grid.toRows)
def box27686_28_gram929_left : Option (Grid 12) := box27686_28_gram929_leftRows.map Grid.ofRows
theorem box27686_28_gram929_left_eq : splitChild? row27686Orientation.signs box27686_28_gram929_run0 0 0 3 7 (-14329785043531) false = box27686_28_gram929_left := by decide +kernel

def box27686_28_gram929_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram929_run0 0 0 3 7 (-14329785043531) true).map Grid.toRows)
def box27686_28_gram929_right : Option (Grid 12) := box27686_28_gram929_rightRows.map Grid.ofRows
theorem box27686_28_gram929_right_eq : splitChild? row27686Orientation.signs box27686_28_gram929_run0 0 0 3 7 (-14329785043531) true = box27686_28_gram929_right := by decide +kernel

def box27686_28_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram926_right.bind (run row27686Orientation.signs 1 0x3270))).map Grid.toRows)
def box27686_28_gram954_run0 : Option (Grid 12) := box27686_28_gram954_run0Rows.map Grid.ofRows
theorem box27686_28_gram954_run0_eq : (box27686_28_gram926_right.bind (run row27686Orientation.signs 1 0x3270)) = box27686_28_gram954_run0 := by decide +kernel

theorem box27686_28_gram954_run : box27686_28_gram926_right.bind (run row27686Orientation.signs 1 0x3270) = box27686_28_gram954_run0 :=
  box27686_28_gram954_run0_eq

def box27686_28_gram954_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram954_run0 0 0 1 7 (-51324154950002) false).map Grid.toRows)
def box27686_28_gram954_left : Option (Grid 12) := box27686_28_gram954_leftRows.map Grid.ofRows
theorem box27686_28_gram954_left_eq : splitChild? row27686Orientation.signs box27686_28_gram954_run0 0 0 1 7 (-51324154950002) false = box27686_28_gram954_left := by decide +kernel

def box27686_28_gram954_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram954_run0 0 0 1 7 (-51324154950002) true).map Grid.toRows)
def box27686_28_gram954_right : Option (Grid 12) := box27686_28_gram954_rightRows.map Grid.ofRows
theorem box27686_28_gram954_right_eq : splitChild? row27686Orientation.signs box27686_28_gram954_run0 0 0 1 7 (-51324154950002) true = box27686_28_gram954_right := by decide +kernel

def box27686_28_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram954_left.bind (run row27686Orientation.signs 10 0xa931321021739230321043a72173a471a3712130))).map Grid.toRows)
def box27686_28_gram955_run0 : Option (Grid 12) := box27686_28_gram955_run0Rows.map Grid.ofRows
theorem box27686_28_gram955_run0_eq : (box27686_28_gram954_left.bind (run row27686Orientation.signs 10 0xa931321021739230321043a72173a471a3712130)) = box27686_28_gram955_run0 := by decide +kernel

theorem box27686_28_gram955_run : box27686_28_gram954_left.bind (run row27686Orientation.signs 10 0xa931321021739230321043a72173a471a3712130) = box27686_28_gram955_run0 :=
  box27686_28_gram955_run0_eq

def box27686_28_gram955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram955_run0 0 0 1 10 (133086327276353) false).map Grid.toRows)
def box27686_28_gram955_left : Option (Grid 12) := box27686_28_gram955_leftRows.map Grid.ofRows
theorem box27686_28_gram955_left_eq : splitChild? row27686Orientation.signs box27686_28_gram955_run0 0 0 1 10 (133086327276353) false = box27686_28_gram955_left := by decide +kernel

def box27686_28_gram955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram955_run0 0 0 1 10 (133086327276353) true).map Grid.toRows)
def box27686_28_gram955_right : Option (Grid 12) := box27686_28_gram955_rightRows.map Grid.ofRows
theorem box27686_28_gram955_right_eq : splitChild? row27686Orientation.signs box27686_28_gram955_run0 0 0 1 10 (133086327276353) true = box27686_28_gram955_right := by decide +kernel

theorem box27686_28_gram956_run : box27686_28_gram955_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram955_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram955_left

def box27686_28_gram956_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram955_left 0 0 3 7 (9193845359897) false).map Grid.toRows)
def box27686_28_gram956_left : Option (Grid 12) := box27686_28_gram956_leftRows.map Grid.ofRows
theorem box27686_28_gram956_left_eq : splitChild? row27686Orientation.signs box27686_28_gram955_left 0 0 3 7 (9193845359897) false = box27686_28_gram956_left := by decide +kernel

def box27686_28_gram956_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram955_left 0 0 3 7 (9193845359897) true).map Grid.toRows)
def box27686_28_gram956_right : Option (Grid 12) := box27686_28_gram956_rightRows.map Grid.ofRows
theorem box27686_28_gram956_right_eq : splitChild? row27686Orientation.signs box27686_28_gram955_left 0 0 3 7 (9193845359897) true = box27686_28_gram956_right := by decide +kernel

def box27686_28_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram956_left.bind (run row27686Orientation.signs 8 0x21732130632032102173213032102173))).map Grid.toRows)
def box27686_28_gram957_run0 : Option (Grid 12) := box27686_28_gram957_run0Rows.map Grid.ofRows
theorem box27686_28_gram957_run0_eq : (box27686_28_gram956_left.bind (run row27686Orientation.signs 8 0x21732130632032102173213032102173)) = box27686_28_gram957_run0 := by decide +kernel

theorem box27686_28_gram957_run : box27686_28_gram956_left.bind (run row27686Orientation.signs 8 0x21732130632032102173213032102173) = box27686_28_gram957_run0 :=
  box27686_28_gram957_run0_eq

def box27686_28_gram957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram957_run0 0 0 1 7 (-62597051295648) false).map Grid.toRows)
def box27686_28_gram957_left : Option (Grid 12) := box27686_28_gram957_leftRows.map Grid.ofRows
theorem box27686_28_gram957_left_eq : splitChild? row27686Orientation.signs box27686_28_gram957_run0 0 0 1 7 (-62597051295648) false = box27686_28_gram957_left := by decide +kernel

def box27686_28_gram957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram957_run0 0 0 1 7 (-62597051295648) true).map Grid.toRows)
def box27686_28_gram957_right : Option (Grid 12) := box27686_28_gram957_rightRows.map Grid.ofRows
theorem box27686_28_gram957_right_eq : splitChild? row27686Orientation.signs box27686_28_gram957_run0 0 0 1 7 (-62597051295648) true = box27686_28_gram957_right := by decide +kernel

def box27686_28_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram956_right.bind (run row27686Orientation.signs 2 0x60727031))).map Grid.toRows)
def box27686_28_gram972_run0 : Option (Grid 12) := box27686_28_gram972_run0Rows.map Grid.ofRows
theorem box27686_28_gram972_run0_eq : (box27686_28_gram956_right.bind (run row27686Orientation.signs 2 0x60727031)) = box27686_28_gram972_run0 := by decide +kernel

theorem box27686_28_gram972_run : box27686_28_gram956_right.bind (run row27686Orientation.signs 2 0x60727031) = box27686_28_gram972_run0 :=
  box27686_28_gram972_run0_eq

def box27686_28_gram972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram972_run0 0 0 1 7 (-62597051295648) false).map Grid.toRows)
def box27686_28_gram972_left : Option (Grid 12) := box27686_28_gram972_leftRows.map Grid.ofRows
theorem box27686_28_gram972_left_eq : splitChild? row27686Orientation.signs box27686_28_gram972_run0 0 0 1 7 (-62597051295648) false = box27686_28_gram972_left := by decide +kernel

def box27686_28_gram972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram972_run0 0 0 1 7 (-62597051295648) true).map Grid.toRows)
def box27686_28_gram972_right : Option (Grid 12) := box27686_28_gram972_rightRows.map Grid.ofRows
theorem box27686_28_gram972_right_eq : splitChild? row27686Orientation.signs box27686_28_gram972_run0 0 0 1 7 (-62597051295648) true = box27686_28_gram972_right := by decide +kernel

def box27686_28_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram955_right.bind (run row27686Orientation.signs 6 0x605250315273537187a175a1))).map Grid.toRows)
def box27686_28_gram987_run0 : Option (Grid 12) := box27686_28_gram987_run0Rows.map Grid.ofRows
theorem box27686_28_gram987_run0_eq : (box27686_28_gram955_right.bind (run row27686Orientation.signs 6 0x605250315273537187a175a1)) = box27686_28_gram987_run0 := by decide +kernel

theorem box27686_28_gram987_run : box27686_28_gram955_right.bind (run row27686Orientation.signs 6 0x605250315273537187a175a1) = box27686_28_gram987_run0 :=
  box27686_28_gram987_run0_eq

def box27686_28_gram987_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram987_run0 0 0 3 7 (9193845359897) false).map Grid.toRows)
def box27686_28_gram987_left : Option (Grid 12) := box27686_28_gram987_leftRows.map Grid.ofRows
theorem box27686_28_gram987_left_eq : splitChild? row27686Orientation.signs box27686_28_gram987_run0 0 0 3 7 (9193845359897) false = box27686_28_gram987_left := by decide +kernel

def box27686_28_gram987_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram987_run0 0 0 3 7 (9193845359897) true).map Grid.toRows)
def box27686_28_gram987_right : Option (Grid 12) := box27686_28_gram987_rightRows.map Grid.ofRows
theorem box27686_28_gram987_right_eq : splitChild? row27686Orientation.signs box27686_28_gram987_run0 0 0 3 7 (9193845359897) true = box27686_28_gram987_right := by decide +kernel

def box27686_28_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram987_right.bind (run row27686Orientation.signs 4 0x6320605252735073))).map Grid.toRows)
def box27686_28_gram995_run0 : Option (Grid 12) := box27686_28_gram995_run0Rows.map Grid.ofRows
theorem box27686_28_gram995_run0_eq : (box27686_28_gram987_right.bind (run row27686Orientation.signs 4 0x6320605252735073)) = box27686_28_gram995_run0 := by decide +kernel

theorem box27686_28_gram995_run : box27686_28_gram987_right.bind (run row27686Orientation.signs 4 0x6320605252735073) = box27686_28_gram995_run0 :=
  box27686_28_gram995_run0_eq

def box27686_28_gram995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram995_run0 0 0 1 7 (-62597051295648) false).map Grid.toRows)
def box27686_28_gram995_left : Option (Grid 12) := box27686_28_gram995_leftRows.map Grid.ofRows
theorem box27686_28_gram995_left_eq : splitChild? row27686Orientation.signs box27686_28_gram995_run0 0 0 1 7 (-62597051295648) false = box27686_28_gram995_left := by decide +kernel

def box27686_28_gram995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram995_run0 0 0 1 7 (-62597051295648) true).map Grid.toRows)
def box27686_28_gram995_right : Option (Grid 12) := box27686_28_gram995_rightRows.map Grid.ofRows
theorem box27686_28_gram995_right_eq : splitChild? row27686Orientation.signs box27686_28_gram995_run0 0 0 1 7 (-62597051295648) true = box27686_28_gram995_right := by decide +kernel

def box27686_28_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram954_right.bind (run row27686Orientation.signs 31 0x217321303210217371322130321061a52173213032102173a65363522130321052732173765353712130632032102173213032102173607275a170312130))).map Grid.toRows)
def box27686_28_gram1008_run0 : Option (Grid 12) := box27686_28_gram1008_run0Rows.map Grid.ofRows
theorem box27686_28_gram1008_run0_eq : (box27686_28_gram954_right.bind (run row27686Orientation.signs 31 0x217321303210217371322130321061a52173213032102173a65363522130321052732173765353712130632032102173213032102173607275a170312130)) = box27686_28_gram1008_run0 := by decide +kernel

theorem box27686_28_gram1008_run : box27686_28_gram954_right.bind (run row27686Orientation.signs 31 0x217321303210217371322130321061a52173213032102173a65363522130321052732173765353712130632032102173213032102173607275a170312130) = box27686_28_gram1008_run0 :=
  box27686_28_gram1008_run0_eq

def box27686_28_gram1008_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1008_run0 0 0 1 10 (133086327276353) false).map Grid.toRows)
def box27686_28_gram1008_left : Option (Grid 12) := box27686_28_gram1008_leftRows.map Grid.ofRows
theorem box27686_28_gram1008_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1008_run0 0 0 1 10 (133086327276353) false = box27686_28_gram1008_left := by decide +kernel

def box27686_28_gram1008_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1008_run0 0 0 1 10 (133086327276353) true).map Grid.toRows)
def box27686_28_gram1008_right : Option (Grid 12) := box27686_28_gram1008_rightRows.map Grid.ofRows
theorem box27686_28_gram1008_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1008_run0 0 0 1 10 (133086327276353) true = box27686_28_gram1008_right := by decide +kernel

theorem box27686_28_gram1030_run : box27686_28_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram0_right

def box27686_28_gram1030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram0_right 0 0 3 7 (115050182175325) false).map Grid.toRows)
def box27686_28_gram1030_left : Option (Grid 12) := box27686_28_gram1030_leftRows.map Grid.ofRows
theorem box27686_28_gram1030_left_eq : splitChild? row27686Orientation.signs box27686_28_gram0_right 0 0 3 7 (115050182175325) false = box27686_28_gram1030_left := by decide +kernel

def box27686_28_gram1030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram0_right 0 0 3 7 (115050182175325) true).map Grid.toRows)
def box27686_28_gram1030_right : Option (Grid 12) := box27686_28_gram1030_rightRows.map Grid.ofRows
theorem box27686_28_gram1030_right_eq : splitChild? row27686Orientation.signs box27686_28_gram0_right 0 0 3 7 (115050182175325) true = box27686_28_gram1030_right := by decide +kernel

theorem box27686_28_gram1031_run : box27686_28_gram1030_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1030_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1030_left

def box27686_28_gram1031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1030_left 0 0 1 10 (118961533023874) false).map Grid.toRows)
def box27686_28_gram1031_left : Option (Grid 12) := box27686_28_gram1031_leftRows.map Grid.ofRows
theorem box27686_28_gram1031_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1030_left 0 0 1 10 (118961533023874) false = box27686_28_gram1031_left := by decide +kernel

def box27686_28_gram1031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1030_left 0 0 1 10 (118961533023874) true).map Grid.toRows)
def box27686_28_gram1031_right : Option (Grid 12) := box27686_28_gram1031_rightRows.map Grid.ofRows
theorem box27686_28_gram1031_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1030_left 0 0 1 10 (118961533023874) true = box27686_28_gram1031_right := by decide +kernel

theorem box27686_28_gram1032_run : box27686_28_gram1031_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1031_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1031_left

def box27686_28_gram1032_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1031_left 0 0 1 7 (-117647923600953) false).map Grid.toRows)
def box27686_28_gram1032_left : Option (Grid 12) := box27686_28_gram1032_leftRows.map Grid.ofRows
theorem box27686_28_gram1032_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1031_left 0 0 1 7 (-117647923600953) false = box27686_28_gram1032_left := by decide +kernel

def box27686_28_gram1032_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1031_left 0 0 1 7 (-117647923600953) true).map Grid.toRows)
def box27686_28_gram1032_right : Option (Grid 12) := box27686_28_gram1032_rightRows.map Grid.ofRows
theorem box27686_28_gram1032_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1031_left 0 0 1 7 (-117647923600953) true = box27686_28_gram1032_right := by decide +kernel

theorem box27686_28_gram1068_run : box27686_28_gram1032_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1032_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1032_right

def box27686_28_gram1068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1032_right 0 0 3 7 (68002921368468) false).map Grid.toRows)
def box27686_28_gram1068_left : Option (Grid 12) := box27686_28_gram1068_leftRows.map Grid.ofRows
theorem box27686_28_gram1068_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1032_right 0 0 3 7 (68002921368468) false = box27686_28_gram1068_left := by decide +kernel

def box27686_28_gram1068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1032_right 0 0 3 7 (68002921368468) true).map Grid.toRows)
def box27686_28_gram1068_right : Option (Grid 12) := box27686_28_gram1068_rightRows.map Grid.ofRows
theorem box27686_28_gram1068_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1032_right 0 0 3 7 (68002921368468) true = box27686_28_gram1068_right := by decide +kernel

theorem box27686_28_gram1069_run : box27686_28_gram1068_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1068_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1068_left

def box27686_28_gram1069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1068_left 0 0 1 10 (73869947641292) false).map Grid.toRows)
def box27686_28_gram1069_left : Option (Grid 12) := box27686_28_gram1069_leftRows.map Grid.ofRows
theorem box27686_28_gram1069_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1068_left 0 0 1 10 (73869947641292) false = box27686_28_gram1069_left := by decide +kernel

def box27686_28_gram1069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1068_left 0 0 1 10 (73869947641292) true).map Grid.toRows)
def box27686_28_gram1069_right : Option (Grid 12) := box27686_28_gram1069_rightRows.map Grid.ofRows
theorem box27686_28_gram1069_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1068_left 0 0 1 10 (73869947641292) true = box27686_28_gram1069_right := by decide +kernel

theorem box27686_28_gram1070_run : box27686_28_gram1069_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1069_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1069_left

def box27686_28_gram1070_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1069_left 0 0 1 7 (-73213142929832) false).map Grid.toRows)
def box27686_28_gram1070_left : Option (Grid 12) := box27686_28_gram1070_leftRows.map Grid.ofRows
theorem box27686_28_gram1070_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1069_left 0 0 1 7 (-73213142929832) false = box27686_28_gram1070_left := by decide +kernel

def box27686_28_gram1070_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1069_left 0 0 1 7 (-73213142929832) true).map Grid.toRows)
def box27686_28_gram1070_right : Option (Grid 12) := box27686_28_gram1070_rightRows.map Grid.ofRows
theorem box27686_28_gram1070_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1069_left 0 0 1 7 (-73213142929832) true = box27686_28_gram1070_right := by decide +kernel

theorem box27686_28_gram1106_run : box27686_28_gram1070_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1070_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1070_right

def box27686_28_gram1106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1070_right 0 0 3 7 (44479290965040) false).map Grid.toRows)
def box27686_28_gram1106_left : Option (Grid 12) := box27686_28_gram1106_leftRows.map Grid.ofRows
theorem box27686_28_gram1106_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1070_right 0 0 3 7 (44479290965040) false = box27686_28_gram1106_left := by decide +kernel

def box27686_28_gram1106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1070_right 0 0 3 7 (44479290965040) true).map Grid.toRows)
def box27686_28_gram1106_right : Option (Grid 12) := box27686_28_gram1106_rightRows.map Grid.ofRows
theorem box27686_28_gram1106_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1070_right 0 0 3 7 (44479290965040) true = box27686_28_gram1106_right := by decide +kernel

theorem box27686_28_gram1107_run : box27686_28_gram1106_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1106_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1106_left

def box27686_28_gram1107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1106_left 0 0 1 10 (51324154950001) false).map Grid.toRows)
def box27686_28_gram1107_left : Option (Grid 12) := box27686_28_gram1107_leftRows.map Grid.ofRows
theorem box27686_28_gram1107_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1106_left 0 0 1 10 (51324154950001) false = box27686_28_gram1107_left := by decide +kernel

def box27686_28_gram1107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1106_left 0 0 1 10 (51324154950001) true).map Grid.toRows)
def box27686_28_gram1107_right : Option (Grid 12) := box27686_28_gram1107_rightRows.map Grid.ofRows
theorem box27686_28_gram1107_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1106_left 0 0 1 10 (51324154950001) true = box27686_28_gram1107_right := by decide +kernel

theorem box27686_28_gram1134_run : box27686_28_gram1106_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1106_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1106_right

def box27686_28_gram1134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1106_right 0 0 1 10 (51324154950001) false).map Grid.toRows)
def box27686_28_gram1134_left : Option (Grid 12) := box27686_28_gram1134_leftRows.map Grid.ofRows
theorem box27686_28_gram1134_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1106_right 0 0 1 10 (51324154950001) false = box27686_28_gram1134_left := by decide +kernel

def box27686_28_gram1134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1106_right 0 0 1 10 (51324154950001) true).map Grid.toRows)
def box27686_28_gram1134_right : Option (Grid 12) := box27686_28_gram1134_rightRows.map Grid.ofRows
theorem box27686_28_gram1134_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1106_right 0 0 1 10 (51324154950001) true = box27686_28_gram1134_right := by decide +kernel

theorem box27686_28_gram1152_run : box27686_28_gram1134_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1134_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1134_right

def box27686_28_gram1152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1134_right 0 0 1 7 (-50995752594271) false).map Grid.toRows)
def box27686_28_gram1152_left : Option (Grid 12) := box27686_28_gram1152_leftRows.map Grid.ofRows
theorem box27686_28_gram1152_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1134_right 0 0 1 7 (-50995752594271) false = box27686_28_gram1152_left := by decide +kernel

def box27686_28_gram1152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1134_right 0 0 1 7 (-50995752594271) true).map Grid.toRows)
def box27686_28_gram1152_right : Option (Grid 12) := box27686_28_gram1152_rightRows.map Grid.ofRows
theorem box27686_28_gram1152_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1134_right 0 0 1 7 (-50995752594271) true = box27686_28_gram1152_right := by decide +kernel

theorem box27686_28_gram1154_run : box27686_28_gram1152_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1152_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1152_right

def box27686_28_gram1154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1152_right 0 0 3 7 (56241106166754) false).map Grid.toRows)
def box27686_28_gram1154_left : Option (Grid 12) := box27686_28_gram1154_leftRows.map Grid.ofRows
theorem box27686_28_gram1154_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1152_right 0 0 3 7 (56241106166754) false = box27686_28_gram1154_left := by decide +kernel

def box27686_28_gram1154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1152_right 0 0 3 7 (56241106166754) true).map Grid.toRows)
def box27686_28_gram1154_right : Option (Grid 12) := box27686_28_gram1154_rightRows.map Grid.ofRows
theorem box27686_28_gram1154_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1152_right 0 0 3 7 (56241106166754) true = box27686_28_gram1154_right := by decide +kernel

theorem box27686_28_gram1173_run : box27686_28_gram1069_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1069_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1069_right

def box27686_28_gram1173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1069_right 0 0 1 7 (-73213142929832) false).map Grid.toRows)
def box27686_28_gram1173_left : Option (Grid 12) := box27686_28_gram1173_leftRows.map Grid.ofRows
theorem box27686_28_gram1173_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1069_right 0 0 1 7 (-73213142929832) false = box27686_28_gram1173_left := by decide +kernel

def box27686_28_gram1173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1069_right 0 0 1 7 (-73213142929832) true).map Grid.toRows)
def box27686_28_gram1173_right : Option (Grid 12) := box27686_28_gram1173_rightRows.map Grid.ofRows
theorem box27686_28_gram1173_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1069_right 0 0 1 7 (-73213142929832) true = box27686_28_gram1173_right := by decide +kernel

theorem box27686_28_gram1174_run : box27686_28_gram1173_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1173_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1173_left

def box27686_28_gram1174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1173_left 0 0 3 7 (44479290965040) false).map Grid.toRows)
def box27686_28_gram1174_left : Option (Grid 12) := box27686_28_gram1174_leftRows.map Grid.ofRows
theorem box27686_28_gram1174_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1173_left 0 0 3 7 (44479290965040) false = box27686_28_gram1174_left := by decide +kernel

def box27686_28_gram1174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1173_left 0 0 3 7 (44479290965040) true).map Grid.toRows)
def box27686_28_gram1174_right : Option (Grid 12) := box27686_28_gram1174_rightRows.map Grid.ofRows
theorem box27686_28_gram1174_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1173_left 0 0 3 7 (44479290965040) true = box27686_28_gram1174_right := by decide +kernel

theorem box27686_28_gram1227_run : box27686_28_gram1173_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1173_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1173_right

def box27686_28_gram1227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1173_right 0 0 3 7 (44479290965040) false).map Grid.toRows)
def box27686_28_gram1227_left : Option (Grid 12) := box27686_28_gram1227_leftRows.map Grid.ofRows
theorem box27686_28_gram1227_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1173_right 0 0 3 7 (44479290965040) false = box27686_28_gram1227_left := by decide +kernel

def box27686_28_gram1227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1173_right 0 0 3 7 (44479290965040) true).map Grid.toRows)
def box27686_28_gram1227_right : Option (Grid 12) := box27686_28_gram1227_rightRows.map Grid.ofRows
theorem box27686_28_gram1227_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1173_right 0 0 3 7 (44479290965040) true = box27686_28_gram1227_right := by decide +kernel

theorem box27686_28_gram1228_run : box27686_28_gram1227_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1227_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1227_left

def box27686_28_gram1228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1227_left 0 0 1 10 (96415740332583) false).map Grid.toRows)
def box27686_28_gram1228_left : Option (Grid 12) := box27686_28_gram1228_leftRows.map Grid.ofRows
theorem box27686_28_gram1228_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1227_left 0 0 1 10 (96415740332583) false = box27686_28_gram1228_left := by decide +kernel

def box27686_28_gram1228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1227_left 0 0 1 10 (96415740332583) true).map Grid.toRows)
def box27686_28_gram1228_right : Option (Grid 12) := box27686_28_gram1228_rightRows.map Grid.ofRows
theorem box27686_28_gram1228_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1227_left 0 0 1 10 (96415740332583) true = box27686_28_gram1228_right := by decide +kernel

theorem box27686_28_gram1229_run : box27686_28_gram1228_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1228_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1228_left

def box27686_28_gram1229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1228_left 0 0 1 7 (-50995752594271) false).map Grid.toRows)
def box27686_28_gram1229_left : Option (Grid 12) := box27686_28_gram1229_leftRows.map Grid.ofRows
theorem box27686_28_gram1229_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1228_left 0 0 1 7 (-50995752594271) false = box27686_28_gram1229_left := by decide +kernel

def box27686_28_gram1229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1228_left 0 0 1 7 (-50995752594271) true).map Grid.toRows)
def box27686_28_gram1229_right : Option (Grid 12) := box27686_28_gram1229_rightRows.map Grid.ofRows
theorem box27686_28_gram1229_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1228_left 0 0 1 7 (-50995752594271) true = box27686_28_gram1229_right := by decide +kernel

theorem box27686_28_gram1256_run : box27686_28_gram1228_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1228_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1228_right

def box27686_28_gram1256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1228_right 0 0 1 7 (-50995752594271) false).map Grid.toRows)
def box27686_28_gram1256_left : Option (Grid 12) := box27686_28_gram1256_leftRows.map Grid.ofRows
theorem box27686_28_gram1256_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1228_right 0 0 1 7 (-50995752594271) false = box27686_28_gram1256_left := by decide +kernel

def box27686_28_gram1256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1228_right 0 0 1 7 (-50995752594271) true).map Grid.toRows)
def box27686_28_gram1256_right : Option (Grid 12) := box27686_28_gram1256_rightRows.map Grid.ofRows
theorem box27686_28_gram1256_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1228_right 0 0 1 7 (-50995752594271) true = box27686_28_gram1256_right := by decide +kernel

def box27686_28_gram1257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1256_left.bind (run row27686Orientation.signs 4 0x43a7a471a3717031))).map Grid.toRows)
def box27686_28_gram1257_run0 : Option (Grid 12) := box27686_28_gram1257_run0Rows.map Grid.ofRows
theorem box27686_28_gram1257_run0_eq : (box27686_28_gram1256_left.bind (run row27686Orientation.signs 4 0x43a7a471a3717031)) = box27686_28_gram1257_run0 := by decide +kernel

theorem box27686_28_gram1257_run : box27686_28_gram1256_left.bind (run row27686Orientation.signs 4 0x43a7a471a3717031) = box27686_28_gram1257_run0 :=
  box27686_28_gram1257_run0_eq

def box27686_28_gram1257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1257_run0 0 0 3 7 (32717475763326) false).map Grid.toRows)
def box27686_28_gram1257_left : Option (Grid 12) := box27686_28_gram1257_leftRows.map Grid.ofRows
theorem box27686_28_gram1257_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1257_run0 0 0 3 7 (32717475763326) false = box27686_28_gram1257_left := by decide +kernel

def box27686_28_gram1257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1257_run0 0 0 3 7 (32717475763326) true).map Grid.toRows)
def box27686_28_gram1257_right : Option (Grid 12) := box27686_28_gram1257_rightRows.map Grid.ofRows
theorem box27686_28_gram1257_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1257_run0 0 0 3 7 (32717475763326) true = box27686_28_gram1257_right := by decide +kernel

def box27686_28_gram1280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1256_right.bind (run row27686Orientation.signs 15 0x217321303210217321303210217321303210213032102130321075a1a471))).map Grid.toRows)
def box27686_28_gram1280_run0 : Option (Grid 12) := box27686_28_gram1280_run0Rows.map Grid.ofRows
theorem box27686_28_gram1280_run0_eq : (box27686_28_gram1256_right.bind (run row27686Orientation.signs 15 0x217321303210217321303210217321303210213032102130321075a1a471)) = box27686_28_gram1280_run0 := by decide +kernel

theorem box27686_28_gram1280_run : box27686_28_gram1256_right.bind (run row27686Orientation.signs 15 0x217321303210217321303210217321303210213032102130321075a1a471) = box27686_28_gram1280_run0 :=
  box27686_28_gram1280_run0_eq

def box27686_28_gram1280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1280_run0 0 0 3 7 (32717475763326) false).map Grid.toRows)
def box27686_28_gram1280_left : Option (Grid 12) := box27686_28_gram1280_leftRows.map Grid.ofRows
theorem box27686_28_gram1280_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1280_run0 0 0 3 7 (32717475763326) false = box27686_28_gram1280_left := by decide +kernel

def box27686_28_gram1280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1280_run0 0 0 3 7 (32717475763326) true).map Grid.toRows)
def box27686_28_gram1280_right : Option (Grid 12) := box27686_28_gram1280_rightRows.map Grid.ofRows
theorem box27686_28_gram1280_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1280_run0 0 0 3 7 (32717475763326) true = box27686_28_gram1280_right := by decide +kernel

theorem box27686_28_gram1301_run : box27686_28_gram1227_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1227_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1227_right

def box27686_28_gram1301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1227_right 0 0 1 10 (96415740332583) false).map Grid.toRows)
def box27686_28_gram1301_left : Option (Grid 12) := box27686_28_gram1301_leftRows.map Grid.ofRows
theorem box27686_28_gram1301_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1227_right 0 0 1 10 (96415740332583) false = box27686_28_gram1301_left := by decide +kernel

def box27686_28_gram1301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1227_right 0 0 1 10 (96415740332583) true).map Grid.toRows)
def box27686_28_gram1301_right : Option (Grid 12) := box27686_28_gram1301_rightRows.map Grid.ofRows
theorem box27686_28_gram1301_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1227_right 0 0 1 10 (96415740332583) true = box27686_28_gram1301_right := by decide +kernel

theorem box27686_28_gram1302_run : box27686_28_gram1301_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1301_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1301_left

def box27686_28_gram1302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1301_left 0 0 1 7 (-50995752594271) false).map Grid.toRows)
def box27686_28_gram1302_left : Option (Grid 12) := box27686_28_gram1302_leftRows.map Grid.ofRows
theorem box27686_28_gram1302_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1301_left 0 0 1 7 (-50995752594271) false = box27686_28_gram1302_left := by decide +kernel

def box27686_28_gram1302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1301_left 0 0 1 7 (-50995752594271) true).map Grid.toRows)
def box27686_28_gram1302_right : Option (Grid 12) := box27686_28_gram1302_rightRows.map Grid.ofRows
theorem box27686_28_gram1302_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1301_left 0 0 1 7 (-50995752594271) true = box27686_28_gram1302_right := by decide +kernel

theorem box27686_28_gram1310_run : box27686_28_gram1302_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1302_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1302_right

def box27686_28_gram1310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1302_right 0 0 3 7 (56241106166754) false).map Grid.toRows)
def box27686_28_gram1310_left : Option (Grid 12) := box27686_28_gram1310_leftRows.map Grid.ofRows
theorem box27686_28_gram1310_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1302_right 0 0 3 7 (56241106166754) false = box27686_28_gram1310_left := by decide +kernel

def box27686_28_gram1310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1302_right 0 0 3 7 (56241106166754) true).map Grid.toRows)
def box27686_28_gram1310_right : Option (Grid 12) := box27686_28_gram1310_rightRows.map Grid.ofRows
theorem box27686_28_gram1310_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1302_right 0 0 3 7 (56241106166754) true = box27686_28_gram1310_right := by decide +kernel

theorem box27686_28_gram1335_run : box27686_28_gram1301_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1301_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1301_right

def box27686_28_gram1335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1301_right 0 0 1 7 (-50995752594271) false).map Grid.toRows)
def box27686_28_gram1335_left : Option (Grid 12) := box27686_28_gram1335_leftRows.map Grid.ofRows
theorem box27686_28_gram1335_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1301_right 0 0 1 7 (-50995752594271) false = box27686_28_gram1335_left := by decide +kernel

def box27686_28_gram1335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1301_right 0 0 1 7 (-50995752594271) true).map Grid.toRows)
def box27686_28_gram1335_right : Option (Grid 12) := box27686_28_gram1335_rightRows.map Grid.ofRows
theorem box27686_28_gram1335_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1301_right 0 0 1 7 (-50995752594271) true = box27686_28_gram1335_right := by decide +kernel

def box27686_28_gram1336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1335_left.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
def box27686_28_gram1336_run0 : Option (Grid 12) := box27686_28_gram1336_run0Rows.map Grid.ofRows
theorem box27686_28_gram1336_run0_eq : (box27686_28_gram1335_left.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_28_gram1336_run0 := by decide +kernel

theorem box27686_28_gram1336_run : box27686_28_gram1335_left.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_28_gram1336_run0 :=
  box27686_28_gram1336_run0_eq

def box27686_28_gram1336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1336_run0 0 0 3 7 (56241106166754) false).map Grid.toRows)
def box27686_28_gram1336_left : Option (Grid 12) := box27686_28_gram1336_leftRows.map Grid.ofRows
theorem box27686_28_gram1336_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1336_run0 0 0 3 7 (56241106166754) false = box27686_28_gram1336_left := by decide +kernel

def box27686_28_gram1336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1336_run0 0 0 3 7 (56241106166754) true).map Grid.toRows)
def box27686_28_gram1336_right : Option (Grid 12) := box27686_28_gram1336_rightRows.map Grid.ofRows
theorem box27686_28_gram1336_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1336_run0 0 0 3 7 (56241106166754) true = box27686_28_gram1336_right := by decide +kernel

theorem box27686_28_gram1357_run : box27686_28_gram1335_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1335_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1335_right

def box27686_28_gram1357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1335_right 0 0 3 7 (56241106166754) false).map Grid.toRows)
def box27686_28_gram1357_left : Option (Grid 12) := box27686_28_gram1357_leftRows.map Grid.ofRows
theorem box27686_28_gram1357_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1335_right 0 0 3 7 (56241106166754) false = box27686_28_gram1357_left := by decide +kernel

def box27686_28_gram1357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1335_right 0 0 3 7 (56241106166754) true).map Grid.toRows)
def box27686_28_gram1357_right : Option (Grid 12) := box27686_28_gram1357_rightRows.map Grid.ofRows
theorem box27686_28_gram1357_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1335_right 0 0 3 7 (56241106166754) true = box27686_28_gram1357_right := by decide +kernel

def box27686_28_gram1358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1357_left.bind (run row27686Orientation.signs 14 0x217321303210217332102173213032102173321087a3a37121303210))).map Grid.toRows)
def box27686_28_gram1358_run0 : Option (Grid 12) := box27686_28_gram1358_run0Rows.map Grid.ofRows
theorem box27686_28_gram1358_run0_eq : (box27686_28_gram1357_left.bind (run row27686Orientation.signs 14 0x217321303210217332102173213032102173321087a3a37121303210)) = box27686_28_gram1358_run0 := by decide +kernel

theorem box27686_28_gram1358_run : box27686_28_gram1357_left.bind (run row27686Orientation.signs 14 0x217321303210217332102173213032102173321087a3a37121303210) = box27686_28_gram1358_run0 :=
  box27686_28_gram1358_run0_eq

def box27686_28_gram1358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1358_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
def box27686_28_gram1358_left : Option (Grid 12) := box27686_28_gram1358_leftRows.map Grid.ofRows
theorem box27686_28_gram1358_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1358_run0 0 0 1 10 (107688636678228) false = box27686_28_gram1358_left := by decide +kernel

def box27686_28_gram1358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1358_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
def box27686_28_gram1358_right : Option (Grid 12) := box27686_28_gram1358_rightRows.map Grid.ofRows
theorem box27686_28_gram1358_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1358_run0 0 0 1 10 (107688636678228) true = box27686_28_gram1358_right := by decide +kernel

def box27686_28_gram1373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1357_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031))).map Grid.toRows)
def box27686_28_gram1373_run0 : Option (Grid 12) := box27686_28_gram1373_run0Rows.map Grid.ofRows
theorem box27686_28_gram1373_run0_eq : (box27686_28_gram1357_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031)) = box27686_28_gram1373_run0 := by decide +kernel

theorem box27686_28_gram1373_run : box27686_28_gram1357_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031) = box27686_28_gram1373_run0 :=
  box27686_28_gram1373_run0_eq

def box27686_28_gram1373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1373_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
def box27686_28_gram1373_left : Option (Grid 12) := box27686_28_gram1373_leftRows.map Grid.ofRows
theorem box27686_28_gram1373_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1373_run0 0 0 1 10 (107688636678228) false = box27686_28_gram1373_left := by decide +kernel

def box27686_28_gram1373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1373_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
def box27686_28_gram1373_right : Option (Grid 12) := box27686_28_gram1373_rightRows.map Grid.ofRows
theorem box27686_28_gram1373_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1373_run0 0 0 1 10 (107688636678228) true = box27686_28_gram1373_right := by decide +kernel

theorem box27686_28_gram1394_run : box27686_28_gram1068_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1068_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1068_right

def box27686_28_gram1394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1068_right 0 0 1 10 (73869947641292) false).map Grid.toRows)
def box27686_28_gram1394_left : Option (Grid 12) := box27686_28_gram1394_leftRows.map Grid.ofRows
theorem box27686_28_gram1394_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1068_right 0 0 1 10 (73869947641292) false = box27686_28_gram1394_left := by decide +kernel

def box27686_28_gram1394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1068_right 0 0 1 10 (73869947641292) true).map Grid.toRows)
def box27686_28_gram1394_right : Option (Grid 12) := box27686_28_gram1394_rightRows.map Grid.ofRows
theorem box27686_28_gram1394_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1068_right 0 0 1 10 (73869947641292) true = box27686_28_gram1394_right := by decide +kernel

theorem box27686_28_gram1395_run : box27686_28_gram1394_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1394_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1394_left

def box27686_28_gram1395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1394_left 0 0 1 7 (-73213142929832) false).map Grid.toRows)
def box27686_28_gram1395_left : Option (Grid 12) := box27686_28_gram1395_leftRows.map Grid.ofRows
theorem box27686_28_gram1395_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1394_left 0 0 1 7 (-73213142929832) false = box27686_28_gram1395_left := by decide +kernel

def box27686_28_gram1395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1394_left 0 0 1 7 (-73213142929832) true).map Grid.toRows)
def box27686_28_gram1395_right : Option (Grid 12) := box27686_28_gram1395_rightRows.map Grid.ofRows
theorem box27686_28_gram1395_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1394_left 0 0 1 7 (-73213142929832) true = box27686_28_gram1395_right := by decide +kernel

theorem box27686_28_gram1409_run : box27686_28_gram1395_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1395_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1395_right

def box27686_28_gram1409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1395_right 0 0 3 7 (91526551771896) false).map Grid.toRows)
def box27686_28_gram1409_left : Option (Grid 12) := box27686_28_gram1409_leftRows.map Grid.ofRows
theorem box27686_28_gram1409_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1395_right 0 0 3 7 (91526551771896) false = box27686_28_gram1409_left := by decide +kernel

def box27686_28_gram1409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1395_right 0 0 3 7 (91526551771896) true).map Grid.toRows)
def box27686_28_gram1409_right : Option (Grid 12) := box27686_28_gram1409_rightRows.map Grid.ofRows
theorem box27686_28_gram1409_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1395_right 0 0 3 7 (91526551771896) true = box27686_28_gram1409_right := by decide +kernel

def box27686_28_gram1410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1409_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_28_gram1410_run0 : Option (Grid 12) := box27686_28_gram1410_run0Rows.map Grid.ofRows
theorem box27686_28_gram1410_run0_eq : (box27686_28_gram1409_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_28_gram1410_run0 := by decide +kernel

theorem box27686_28_gram1410_run : box27686_28_gram1409_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_28_gram1410_run0 :=
  box27686_28_gram1410_run0_eq

def box27686_28_gram1410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1410_run0 0 0 1 10 (51324154950001) false).map Grid.toRows)
def box27686_28_gram1410_left : Option (Grid 12) := box27686_28_gram1410_leftRows.map Grid.ofRows
theorem box27686_28_gram1410_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1410_run0 0 0 1 10 (51324154950001) false = box27686_28_gram1410_left := by decide +kernel

def box27686_28_gram1410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1410_run0 0 0 1 10 (51324154950001) true).map Grid.toRows)
def box27686_28_gram1410_right : Option (Grid 12) := box27686_28_gram1410_rightRows.map Grid.ofRows
theorem box27686_28_gram1410_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1410_run0 0 0 1 10 (51324154950001) true = box27686_28_gram1410_right := by decide +kernel

theorem box27686_28_gram1432_run : box27686_28_gram1410_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1410_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1410_right

def box27686_28_gram1432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1410_right 0 0 1 7 (-50995752594271) false).map Grid.toRows)
def box27686_28_gram1432_left : Option (Grid 12) := box27686_28_gram1432_leftRows.map Grid.ofRows
theorem box27686_28_gram1432_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1410_right 0 0 1 7 (-50995752594271) false = box27686_28_gram1432_left := by decide +kernel

def box27686_28_gram1432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1410_right 0 0 1 7 (-50995752594271) true).map Grid.toRows)
def box27686_28_gram1432_right : Option (Grid 12) := box27686_28_gram1432_rightRows.map Grid.ofRows
theorem box27686_28_gram1432_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1410_right 0 0 1 7 (-50995752594271) true = box27686_28_gram1432_right := by decide +kernel

theorem box27686_28_gram1434_run : box27686_28_gram1432_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1432_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1432_right

def box27686_28_gram1434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1432_right 0 0 3 7 (79764736570182) false).map Grid.toRows)
def box27686_28_gram1434_left : Option (Grid 12) := box27686_28_gram1434_leftRows.map Grid.ofRows
theorem box27686_28_gram1434_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1432_right 0 0 3 7 (79764736570182) false = box27686_28_gram1434_left := by decide +kernel

def box27686_28_gram1434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1432_right 0 0 3 7 (79764736570182) true).map Grid.toRows)
def box27686_28_gram1434_right : Option (Grid 12) := box27686_28_gram1434_rightRows.map Grid.ofRows
theorem box27686_28_gram1434_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1432_right 0 0 3 7 (79764736570182) true = box27686_28_gram1434_right := by decide +kernel

def box27686_28_gram1450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1434_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_28_gram1450_run0 : Option (Grid 12) := box27686_28_gram1450_run0Rows.map Grid.ofRows
theorem box27686_28_gram1450_run0_eq : (box27686_28_gram1434_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_28_gram1450_run0 := by decide +kernel

theorem box27686_28_gram1450_run : box27686_28_gram1434_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_28_gram1450_run0 :=
  box27686_28_gram1450_run0_eq

def box27686_28_gram1450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1450_run0 0 0 1 10 (62597051295646) false).map Grid.toRows)
def box27686_28_gram1450_left : Option (Grid 12) := box27686_28_gram1450_leftRows.map Grid.ofRows
theorem box27686_28_gram1450_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1450_run0 0 0 1 10 (62597051295646) false = box27686_28_gram1450_left := by decide +kernel

def box27686_28_gram1450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1450_run0 0 0 1 10 (62597051295646) true).map Grid.toRows)
def box27686_28_gram1450_right : Option (Grid 12) := box27686_28_gram1450_rightRows.map Grid.ofRows
theorem box27686_28_gram1450_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1450_run0 0 0 1 10 (62597051295646) true = box27686_28_gram1450_right := by decide +kernel

def box27686_28_gram1473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1409_right.bind (run row27686Orientation.signs 2 0x84314371))).map Grid.toRows)
def box27686_28_gram1473_run0 : Option (Grid 12) := box27686_28_gram1473_run0Rows.map Grid.ofRows
theorem box27686_28_gram1473_run0_eq : (box27686_28_gram1409_right.bind (run row27686Orientation.signs 2 0x84314371)) = box27686_28_gram1473_run0 := by decide +kernel

theorem box27686_28_gram1473_run : box27686_28_gram1409_right.bind (run row27686Orientation.signs 2 0x84314371) = box27686_28_gram1473_run0 :=
  box27686_28_gram1473_run0_eq

def box27686_28_gram1473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1473_run0 0 0 1 10 (51324154950001) false).map Grid.toRows)
def box27686_28_gram1473_left : Option (Grid 12) := box27686_28_gram1473_leftRows.map Grid.ofRows
theorem box27686_28_gram1473_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1473_run0 0 0 1 10 (51324154950001) false = box27686_28_gram1473_left := by decide +kernel

def box27686_28_gram1473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1473_run0 0 0 1 10 (51324154950001) true).map Grid.toRows)
def box27686_28_gram1473_right : Option (Grid 12) := box27686_28_gram1473_rightRows.map Grid.ofRows
theorem box27686_28_gram1473_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1473_run0 0 0 1 10 (51324154950001) true = box27686_28_gram1473_right := by decide +kernel

theorem box27686_28_gram1491_run : box27686_28_gram1473_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1473_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1473_right

def box27686_28_gram1491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1473_right 0 0 1 7 (-50995752594271) false).map Grid.toRows)
def box27686_28_gram1491_left : Option (Grid 12) := box27686_28_gram1491_leftRows.map Grid.ofRows
theorem box27686_28_gram1491_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1473_right 0 0 1 7 (-50995752594271) false = box27686_28_gram1491_left := by decide +kernel

def box27686_28_gram1491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1473_right 0 0 1 7 (-50995752594271) true).map Grid.toRows)
def box27686_28_gram1491_right : Option (Grid 12) := box27686_28_gram1491_rightRows.map Grid.ofRows
theorem box27686_28_gram1491_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1473_right 0 0 1 7 (-50995752594271) true = box27686_28_gram1491_right := by decide +kernel

theorem box27686_28_gram1493_run : box27686_28_gram1491_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1491_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1491_right

def box27686_28_gram1493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1491_right 0 0 3 7 (103288366973610) false).map Grid.toRows)
def box27686_28_gram1493_left : Option (Grid 12) := box27686_28_gram1493_leftRows.map Grid.ofRows
theorem box27686_28_gram1493_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1491_right 0 0 3 7 (103288366973610) false = box27686_28_gram1493_left := by decide +kernel

def box27686_28_gram1493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1491_right 0 0 3 7 (103288366973610) true).map Grid.toRows)
def box27686_28_gram1493_right : Option (Grid 12) := box27686_28_gram1493_rightRows.map Grid.ofRows
theorem box27686_28_gram1493_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1491_right 0 0 3 7 (103288366973610) true = box27686_28_gram1493_right := by decide +kernel

def box27686_28_gram1494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1493_left.bind (run row27686Orientation.signs 8 0x9173978398309273807387a132707031))).map Grid.toRows)
def box27686_28_gram1494_run0 : Option (Grid 12) := box27686_28_gram1494_run0Rows.map Grid.ofRows
theorem box27686_28_gram1494_run0_eq : (box27686_28_gram1493_left.bind (run row27686Orientation.signs 8 0x9173978398309273807387a132707031)) = box27686_28_gram1494_run0 := by decide +kernel

theorem box27686_28_gram1494_run : box27686_28_gram1493_left.bind (run row27686Orientation.signs 8 0x9173978398309273807387a132707031) = box27686_28_gram1494_run0 :=
  box27686_28_gram1494_run0_eq

def box27686_28_gram1494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1494_run0 0 0 1 10 (62597051295646) false).map Grid.toRows)
def box27686_28_gram1494_left : Option (Grid 12) := box27686_28_gram1494_leftRows.map Grid.ofRows
theorem box27686_28_gram1494_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1494_run0 0 0 1 10 (62597051295646) false = box27686_28_gram1494_left := by decide +kernel

def box27686_28_gram1494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1494_run0 0 0 1 10 (62597051295646) true).map Grid.toRows)
def box27686_28_gram1494_right : Option (Grid 12) := box27686_28_gram1494_rightRows.map Grid.ofRows
theorem box27686_28_gram1494_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1494_run0 0 0 1 10 (62597051295646) true = box27686_28_gram1494_right := by decide +kernel

theorem box27686_28_gram1538_run : box27686_28_gram1394_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1394_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1394_right

def box27686_28_gram1538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1394_right 0 0 1 7 (-73213142929832) false).map Grid.toRows)
def box27686_28_gram1538_left : Option (Grid 12) := box27686_28_gram1538_leftRows.map Grid.ofRows
theorem box27686_28_gram1538_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1394_right 0 0 1 7 (-73213142929832) false = box27686_28_gram1538_left := by decide +kernel

def box27686_28_gram1538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1394_right 0 0 1 7 (-73213142929832) true).map Grid.toRows)
def box27686_28_gram1538_right : Option (Grid 12) := box27686_28_gram1538_rightRows.map Grid.ofRows
theorem box27686_28_gram1538_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1394_right 0 0 1 7 (-73213142929832) true = box27686_28_gram1538_right := by decide +kernel

theorem box27686_28_gram1582_run : box27686_28_gram1538_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1538_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1538_right

def box27686_28_gram1582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1538_right 0 0 3 7 (91526551771896) false).map Grid.toRows)
def box27686_28_gram1582_left : Option (Grid 12) := box27686_28_gram1582_leftRows.map Grid.ofRows
theorem box27686_28_gram1582_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1538_right 0 0 3 7 (91526551771896) false = box27686_28_gram1582_left := by decide +kernel

def box27686_28_gram1582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1538_right 0 0 3 7 (91526551771896) true).map Grid.toRows)
def box27686_28_gram1582_right : Option (Grid 12) := box27686_28_gram1582_rightRows.map Grid.ofRows
theorem box27686_28_gram1582_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1538_right 0 0 3 7 (91526551771896) true = box27686_28_gram1582_right := by decide +kernel

theorem box27686_28_gram1583_run : box27686_28_gram1582_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1582_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1582_left

def box27686_28_gram1583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1582_left 0 0 1 10 (96415740332583) false).map Grid.toRows)
def box27686_28_gram1583_left : Option (Grid 12) := box27686_28_gram1583_leftRows.map Grid.ofRows
theorem box27686_28_gram1583_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1582_left 0 0 1 10 (96415740332583) false = box27686_28_gram1583_left := by decide +kernel

def box27686_28_gram1583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1582_left 0 0 1 10 (96415740332583) true).map Grid.toRows)
def box27686_28_gram1583_right : Option (Grid 12) := box27686_28_gram1583_rightRows.map Grid.ofRows
theorem box27686_28_gram1583_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1582_left 0 0 1 10 (96415740332583) true = box27686_28_gram1583_right := by decide +kernel

theorem box27686_28_gram1584_run : box27686_28_gram1583_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1583_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1583_left

def box27686_28_gram1584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1583_left 0 0 1 7 (-50995752594271) false).map Grid.toRows)
def box27686_28_gram1584_left : Option (Grid 12) := box27686_28_gram1584_leftRows.map Grid.ofRows
theorem box27686_28_gram1584_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1583_left 0 0 1 7 (-50995752594271) false = box27686_28_gram1584_left := by decide +kernel

def box27686_28_gram1584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1583_left 0 0 1 7 (-50995752594271) true).map Grid.toRows)
def box27686_28_gram1584_right : Option (Grid 12) := box27686_28_gram1584_rightRows.map Grid.ofRows
theorem box27686_28_gram1584_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1583_left 0 0 1 7 (-50995752594271) true = box27686_28_gram1584_right := by decide +kernel

theorem box27686_28_gram1588_run : box27686_28_gram1584_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1584_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1584_right

def box27686_28_gram1588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1584_right 0 0 3 7 (79764736570182) false).map Grid.toRows)
def box27686_28_gram1588_left : Option (Grid 12) := box27686_28_gram1588_leftRows.map Grid.ofRows
theorem box27686_28_gram1588_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1584_right 0 0 3 7 (79764736570182) false = box27686_28_gram1588_left := by decide +kernel

def box27686_28_gram1588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1584_right 0 0 3 7 (79764736570182) true).map Grid.toRows)
def box27686_28_gram1588_right : Option (Grid 12) := box27686_28_gram1588_rightRows.map Grid.ofRows
theorem box27686_28_gram1588_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1584_right 0 0 3 7 (79764736570182) true = box27686_28_gram1588_right := by decide +kernel

def box27686_28_gram1589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1588_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_28_gram1589_run0 : Option (Grid 12) := box27686_28_gram1589_run0Rows.map Grid.ofRows
theorem box27686_28_gram1589_run0_eq : (box27686_28_gram1588_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_28_gram1589_run0 := by decide +kernel

theorem box27686_28_gram1589_run : box27686_28_gram1588_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_28_gram1589_run0 :=
  box27686_28_gram1589_run0_eq

def box27686_28_gram1589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1589_run0 0 0 1 10 (85142843986937) false).map Grid.toRows)
def box27686_28_gram1589_left : Option (Grid 12) := box27686_28_gram1589_leftRows.map Grid.ofRows
theorem box27686_28_gram1589_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1589_run0 0 0 1 10 (85142843986937) false = box27686_28_gram1589_left := by decide +kernel

def box27686_28_gram1589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1589_run0 0 0 1 10 (85142843986937) true).map Grid.toRows)
def box27686_28_gram1589_right : Option (Grid 12) := box27686_28_gram1589_rightRows.map Grid.ofRows
theorem box27686_28_gram1589_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1589_run0 0 0 1 10 (85142843986937) true = box27686_28_gram1589_right := by decide +kernel

def box27686_28_gram1610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1588_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_28_gram1610_run0 : Option (Grid 12) := box27686_28_gram1610_run0Rows.map Grid.ofRows
theorem box27686_28_gram1610_run0_eq : (box27686_28_gram1588_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_28_gram1610_run0 := by decide +kernel

theorem box27686_28_gram1610_run : box27686_28_gram1588_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_28_gram1610_run0 :=
  box27686_28_gram1610_run0_eq

def box27686_28_gram1610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1610_run0 0 0 1 10 (85142843986937) false).map Grid.toRows)
def box27686_28_gram1610_left : Option (Grid 12) := box27686_28_gram1610_leftRows.map Grid.ofRows
theorem box27686_28_gram1610_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1610_run0 0 0 1 10 (85142843986937) false = box27686_28_gram1610_left := by decide +kernel

def box27686_28_gram1610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1610_run0 0 0 1 10 (85142843986937) true).map Grid.toRows)
def box27686_28_gram1610_right : Option (Grid 12) := box27686_28_gram1610_rightRows.map Grid.ofRows
theorem box27686_28_gram1610_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1610_run0 0 0 1 10 (85142843986937) true = box27686_28_gram1610_right := by decide +kernel

theorem box27686_28_gram1637_run : box27686_28_gram1583_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1583_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1583_right

def box27686_28_gram1637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1583_right 0 0 1 7 (-50995752594271) false).map Grid.toRows)
def box27686_28_gram1637_left : Option (Grid 12) := box27686_28_gram1637_leftRows.map Grid.ofRows
theorem box27686_28_gram1637_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1583_right 0 0 1 7 (-50995752594271) false = box27686_28_gram1637_left := by decide +kernel

def box27686_28_gram1637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1583_right 0 0 1 7 (-50995752594271) true).map Grid.toRows)
def box27686_28_gram1637_right : Option (Grid 12) := box27686_28_gram1637_rightRows.map Grid.ofRows
theorem box27686_28_gram1637_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1583_right 0 0 1 7 (-50995752594271) true = box27686_28_gram1637_right := by decide +kernel

def box27686_28_gram1638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1637_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
def box27686_28_gram1638_run0 : Option (Grid 12) := box27686_28_gram1638_run0Rows.map Grid.ofRows
theorem box27686_28_gram1638_run0_eq : (box27686_28_gram1637_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_28_gram1638_run0 := by decide +kernel

theorem box27686_28_gram1638_run : box27686_28_gram1637_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_28_gram1638_run0 :=
  box27686_28_gram1638_run0_eq

def box27686_28_gram1638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1638_run0 0 0 3 7 (79764736570182) false).map Grid.toRows)
def box27686_28_gram1638_left : Option (Grid 12) := box27686_28_gram1638_leftRows.map Grid.ofRows
theorem box27686_28_gram1638_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1638_run0 0 0 3 7 (79764736570182) false = box27686_28_gram1638_left := by decide +kernel

def box27686_28_gram1638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1638_run0 0 0 3 7 (79764736570182) true).map Grid.toRows)
def box27686_28_gram1638_right : Option (Grid 12) := box27686_28_gram1638_rightRows.map Grid.ofRows
theorem box27686_28_gram1638_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1638_run0 0 0 3 7 (79764736570182) true = box27686_28_gram1638_right := by decide +kernel

theorem box27686_28_gram1663_run : box27686_28_gram1637_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1637_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1637_right

def box27686_28_gram1663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1637_right 0 0 3 7 (79764736570182) false).map Grid.toRows)
def box27686_28_gram1663_left : Option (Grid 12) := box27686_28_gram1663_leftRows.map Grid.ofRows
theorem box27686_28_gram1663_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1637_right 0 0 3 7 (79764736570182) false = box27686_28_gram1663_left := by decide +kernel

def box27686_28_gram1663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1637_right 0 0 3 7 (79764736570182) true).map Grid.toRows)
def box27686_28_gram1663_right : Option (Grid 12) := box27686_28_gram1663_rightRows.map Grid.ofRows
theorem box27686_28_gram1663_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1637_right 0 0 3 7 (79764736570182) true = box27686_28_gram1663_right := by decide +kernel

theorem box27686_28_gram1664_run : box27686_28_gram1663_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1663_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1663_left

def box27686_28_gram1664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1663_left 0 0 1 10 (107688636678228) false).map Grid.toRows)
def box27686_28_gram1664_left : Option (Grid 12) := box27686_28_gram1664_leftRows.map Grid.ofRows
theorem box27686_28_gram1664_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1663_left 0 0 1 10 (107688636678228) false = box27686_28_gram1664_left := by decide +kernel

def box27686_28_gram1664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1663_left 0 0 1 10 (107688636678228) true).map Grid.toRows)
def box27686_28_gram1664_right : Option (Grid 12) := box27686_28_gram1664_rightRows.map Grid.ofRows
theorem box27686_28_gram1664_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1663_left 0 0 1 10 (107688636678228) true = box27686_28_gram1664_right := by decide +kernel

theorem box27686_28_gram1691_run : box27686_28_gram1663_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1663_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1663_right

def box27686_28_gram1691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1663_right 0 0 1 10 (107688636678228) false).map Grid.toRows)
def box27686_28_gram1691_left : Option (Grid 12) := box27686_28_gram1691_leftRows.map Grid.ofRows
theorem box27686_28_gram1691_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1663_right 0 0 1 10 (107688636678228) false = box27686_28_gram1691_left := by decide +kernel

def box27686_28_gram1691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1663_right 0 0 1 10 (107688636678228) true).map Grid.toRows)
def box27686_28_gram1691_right : Option (Grid 12) := box27686_28_gram1691_rightRows.map Grid.ofRows
theorem box27686_28_gram1691_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1663_right 0 0 1 10 (107688636678228) true = box27686_28_gram1691_right := by decide +kernel

theorem box27686_28_gram1722_run : box27686_28_gram1582_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1582_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1582_right

def box27686_28_gram1722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1582_right 0 0 1 10 (96415740332583) false).map Grid.toRows)
def box27686_28_gram1722_left : Option (Grid 12) := box27686_28_gram1722_leftRows.map Grid.ofRows
theorem box27686_28_gram1722_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1582_right 0 0 1 10 (96415740332583) false = box27686_28_gram1722_left := by decide +kernel

def box27686_28_gram1722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1582_right 0 0 1 10 (96415740332583) true).map Grid.toRows)
def box27686_28_gram1722_right : Option (Grid 12) := box27686_28_gram1722_rightRows.map Grid.ofRows
theorem box27686_28_gram1722_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1582_right 0 0 1 10 (96415740332583) true = box27686_28_gram1722_right := by decide +kernel

theorem box27686_28_gram1723_run : box27686_28_gram1722_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1722_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1722_left

def box27686_28_gram1723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1722_left 0 0 1 7 (-50995752594271) false).map Grid.toRows)
def box27686_28_gram1723_left : Option (Grid 12) := box27686_28_gram1723_leftRows.map Grid.ofRows
theorem box27686_28_gram1723_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1722_left 0 0 1 7 (-50995752594271) false = box27686_28_gram1723_left := by decide +kernel

def box27686_28_gram1723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1722_left 0 0 1 7 (-50995752594271) true).map Grid.toRows)
def box27686_28_gram1723_right : Option (Grid 12) := box27686_28_gram1723_rightRows.map Grid.ofRows
theorem box27686_28_gram1723_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1722_left 0 0 1 7 (-50995752594271) true = box27686_28_gram1723_right := by decide +kernel

theorem box27686_28_gram1729_run : box27686_28_gram1723_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1723_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1723_right

def box27686_28_gram1729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1723_right 0 0 3 7 (103288366973610) false).map Grid.toRows)
def box27686_28_gram1729_left : Option (Grid 12) := box27686_28_gram1729_leftRows.map Grid.ofRows
theorem box27686_28_gram1729_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1723_right 0 0 3 7 (103288366973610) false = box27686_28_gram1729_left := by decide +kernel

def box27686_28_gram1729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1723_right 0 0 3 7 (103288366973610) true).map Grid.toRows)
def box27686_28_gram1729_right : Option (Grid 12) := box27686_28_gram1729_rightRows.map Grid.ofRows
theorem box27686_28_gram1729_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1723_right 0 0 3 7 (103288366973610) true = box27686_28_gram1729_right := by decide +kernel

def box27686_28_gram1730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1729_left.bind (run row27686Orientation.signs 3 0x927332707031))).map Grid.toRows)
def box27686_28_gram1730_run0 : Option (Grid 12) := box27686_28_gram1730_run0Rows.map Grid.ofRows
theorem box27686_28_gram1730_run0_eq : (box27686_28_gram1729_left.bind (run row27686Orientation.signs 3 0x927332707031)) = box27686_28_gram1730_run0 := by decide +kernel

theorem box27686_28_gram1730_run : box27686_28_gram1729_left.bind (run row27686Orientation.signs 3 0x927332707031) = box27686_28_gram1730_run0 :=
  box27686_28_gram1730_run0_eq

def box27686_28_gram1730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1730_run0 0 0 1 10 (85142843986937) false).map Grid.toRows)
def box27686_28_gram1730_left : Option (Grid 12) := box27686_28_gram1730_leftRows.map Grid.ofRows
theorem box27686_28_gram1730_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1730_run0 0 0 1 10 (85142843986937) false = box27686_28_gram1730_left := by decide +kernel

def box27686_28_gram1730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1730_run0 0 0 1 10 (85142843986937) true).map Grid.toRows)
def box27686_28_gram1730_right : Option (Grid 12) := box27686_28_gram1730_rightRows.map Grid.ofRows
theorem box27686_28_gram1730_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1730_run0 0 0 1 10 (85142843986937) true = box27686_28_gram1730_right := by decide +kernel

theorem box27686_28_gram1744_run : box27686_28_gram1730_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1730_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1730_right

def box27686_28_gram1744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1730_right 0 0 1 7 (-39887057426491) false).map Grid.toRows)
def box27686_28_gram1744_left : Option (Grid 12) := box27686_28_gram1744_leftRows.map Grid.ofRows
theorem box27686_28_gram1744_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1730_right 0 0 1 7 (-39887057426491) false = box27686_28_gram1744_left := by decide +kernel

def box27686_28_gram1744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1730_right 0 0 1 7 (-39887057426491) true).map Grid.toRows)
def box27686_28_gram1744_right : Option (Grid 12) := box27686_28_gram1744_rightRows.map Grid.ofRows
theorem box27686_28_gram1744_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1730_right 0 0 1 7 (-39887057426491) true = box27686_28_gram1744_right := by decide +kernel

def box27686_28_gram1765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1729_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_28_gram1765_run0 : Option (Grid 12) := box27686_28_gram1765_run0Rows.map Grid.ofRows
theorem box27686_28_gram1765_run0_eq : (box27686_28_gram1729_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_28_gram1765_run0 := by decide +kernel

theorem box27686_28_gram1765_run : box27686_28_gram1729_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_28_gram1765_run0 :=
  box27686_28_gram1765_run0_eq

def box27686_28_gram1765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1765_run0 0 0 1 10 (85142843986937) false).map Grid.toRows)
def box27686_28_gram1765_left : Option (Grid 12) := box27686_28_gram1765_leftRows.map Grid.ofRows
theorem box27686_28_gram1765_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1765_run0 0 0 1 10 (85142843986937) false = box27686_28_gram1765_left := by decide +kernel

def box27686_28_gram1765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1765_run0 0 0 1 10 (85142843986937) true).map Grid.toRows)
def box27686_28_gram1765_right : Option (Grid 12) := box27686_28_gram1765_rightRows.map Grid.ofRows
theorem box27686_28_gram1765_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1765_run0 0 0 1 10 (85142843986937) true = box27686_28_gram1765_right := by decide +kernel

def box27686_28_gram1779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1765_right.bind (run row27686Orientation.signs 2 0x9273a273))).map Grid.toRows)
def box27686_28_gram1779_run0 : Option (Grid 12) := box27686_28_gram1779_run0Rows.map Grid.ofRows
theorem box27686_28_gram1779_run0_eq : (box27686_28_gram1765_right.bind (run row27686Orientation.signs 2 0x9273a273)) = box27686_28_gram1779_run0 := by decide +kernel

theorem box27686_28_gram1779_run : box27686_28_gram1765_right.bind (run row27686Orientation.signs 2 0x9273a273) = box27686_28_gram1779_run0 :=
  box27686_28_gram1779_run0_eq

def box27686_28_gram1779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1779_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
def box27686_28_gram1779_left : Option (Grid 12) := box27686_28_gram1779_leftRows.map Grid.ofRows
theorem box27686_28_gram1779_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1779_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram1779_left := by decide +kernel

def box27686_28_gram1779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1779_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
def box27686_28_gram1779_right : Option (Grid 12) := box27686_28_gram1779_rightRows.map Grid.ofRows
theorem box27686_28_gram1779_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1779_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram1779_right := by decide +kernel

theorem box27686_28_gram1804_run : box27686_28_gram1722_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1722_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1722_right

def box27686_28_gram1804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1722_right 0 0 1 7 (-50995752594271) false).map Grid.toRows)
def box27686_28_gram1804_left : Option (Grid 12) := box27686_28_gram1804_leftRows.map Grid.ofRows
theorem box27686_28_gram1804_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1722_right 0 0 1 7 (-50995752594271) false = box27686_28_gram1804_left := by decide +kernel

def box27686_28_gram1804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1722_right 0 0 1 7 (-50995752594271) true).map Grid.toRows)
def box27686_28_gram1804_right : Option (Grid 12) := box27686_28_gram1804_rightRows.map Grid.ofRows
theorem box27686_28_gram1804_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1722_right 0 0 1 7 (-50995752594271) true = box27686_28_gram1804_right := by decide +kernel

def box27686_28_gram1805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1804_left.bind (run row27686Orientation.signs 7 0xa2733210507375a1a37132717031))).map Grid.toRows)
def box27686_28_gram1805_run0 : Option (Grid 12) := box27686_28_gram1805_run0Rows.map Grid.ofRows
theorem box27686_28_gram1805_run0_eq : (box27686_28_gram1804_left.bind (run row27686Orientation.signs 7 0xa2733210507375a1a37132717031)) = box27686_28_gram1805_run0 := by decide +kernel

theorem box27686_28_gram1805_run : box27686_28_gram1804_left.bind (run row27686Orientation.signs 7 0xa2733210507375a1a37132717031) = box27686_28_gram1805_run0 :=
  box27686_28_gram1805_run0_eq

def box27686_28_gram1805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1805_run0 0 0 3 7 (103288366973610) false).map Grid.toRows)
def box27686_28_gram1805_left : Option (Grid 12) := box27686_28_gram1805_leftRows.map Grid.ofRows
theorem box27686_28_gram1805_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1805_run0 0 0 3 7 (103288366973610) false = box27686_28_gram1805_left := by decide +kernel

def box27686_28_gram1805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1805_run0 0 0 3 7 (103288366973610) true).map Grid.toRows)
def box27686_28_gram1805_right : Option (Grid 12) := box27686_28_gram1805_rightRows.map Grid.ofRows
theorem box27686_28_gram1805_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1805_run0 0 0 3 7 (103288366973610) true = box27686_28_gram1805_right := by decide +kernel

theorem box27686_28_gram1836_run : box27686_28_gram1804_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1804_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1804_right

def box27686_28_gram1836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1804_right 0 0 3 7 (103288366973610) false).map Grid.toRows)
def box27686_28_gram1836_left : Option (Grid 12) := box27686_28_gram1836_leftRows.map Grid.ofRows
theorem box27686_28_gram1836_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1804_right 0 0 3 7 (103288366973610) false = box27686_28_gram1836_left := by decide +kernel

def box27686_28_gram1836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1804_right 0 0 3 7 (103288366973610) true).map Grid.toRows)
def box27686_28_gram1836_right : Option (Grid 12) := box27686_28_gram1836_rightRows.map Grid.ofRows
theorem box27686_28_gram1836_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1804_right 0 0 3 7 (103288366973610) true = box27686_28_gram1836_right := by decide +kernel

theorem box27686_28_gram1837_run : box27686_28_gram1836_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1836_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1836_left

def box27686_28_gram1837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1836_left 0 0 1 10 (107688636678228) false).map Grid.toRows)
def box27686_28_gram1837_left : Option (Grid 12) := box27686_28_gram1837_leftRows.map Grid.ofRows
theorem box27686_28_gram1837_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1836_left 0 0 1 10 (107688636678228) false = box27686_28_gram1837_left := by decide +kernel

def box27686_28_gram1837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1836_left 0 0 1 10 (107688636678228) true).map Grid.toRows)
def box27686_28_gram1837_right : Option (Grid 12) := box27686_28_gram1837_rightRows.map Grid.ofRows
theorem box27686_28_gram1837_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1836_left 0 0 1 10 (107688636678228) true = box27686_28_gram1837_right := by decide +kernel

def box27686_28_gram1878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1836_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_28_gram1878_run0 : Option (Grid 12) := box27686_28_gram1878_run0Rows.map Grid.ofRows
theorem box27686_28_gram1878_run0_eq : (box27686_28_gram1836_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_28_gram1878_run0 := by decide +kernel

theorem box27686_28_gram1878_run : box27686_28_gram1836_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_28_gram1878_run0 :=
  box27686_28_gram1878_run0_eq

def box27686_28_gram1878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1878_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
def box27686_28_gram1878_left : Option (Grid 12) := box27686_28_gram1878_leftRows.map Grid.ofRows
theorem box27686_28_gram1878_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1878_run0 0 0 1 10 (107688636678228) false = box27686_28_gram1878_left := by decide +kernel

def box27686_28_gram1878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1878_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
def box27686_28_gram1878_right : Option (Grid 12) := box27686_28_gram1878_rightRows.map Grid.ofRows
theorem box27686_28_gram1878_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1878_run0 0 0 1 10 (107688636678228) true = box27686_28_gram1878_right := by decide +kernel

theorem box27686_28_gram1907_run : box27686_28_gram1031_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1031_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1031_right

def box27686_28_gram1907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1031_right 0 0 1 7 (-117647923600953) false).map Grid.toRows)
def box27686_28_gram1907_left : Option (Grid 12) := box27686_28_gram1907_leftRows.map Grid.ofRows
theorem box27686_28_gram1907_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1031_right 0 0 1 7 (-117647923600953) false = box27686_28_gram1907_left := by decide +kernel

def box27686_28_gram1907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1031_right 0 0 1 7 (-117647923600953) true).map Grid.toRows)
def box27686_28_gram1907_right : Option (Grid 12) := box27686_28_gram1907_rightRows.map Grid.ofRows
theorem box27686_28_gram1907_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1031_right 0 0 1 7 (-117647923600953) true = box27686_28_gram1907_right := by decide +kernel

theorem box27686_28_gram1933_run : box27686_28_gram1907_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1907_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1907_right

def box27686_28_gram1933_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1907_right 0 0 3 7 (68002921368468) false).map Grid.toRows)
def box27686_28_gram1933_left : Option (Grid 12) := box27686_28_gram1933_leftRows.map Grid.ofRows
theorem box27686_28_gram1933_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1907_right 0 0 3 7 (68002921368468) false = box27686_28_gram1933_left := by decide +kernel

def box27686_28_gram1933_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1907_right 0 0 3 7 (68002921368468) true).map Grid.toRows)
def box27686_28_gram1933_right : Option (Grid 12) := box27686_28_gram1933_rightRows.map Grid.ofRows
theorem box27686_28_gram1933_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1907_right 0 0 3 7 (68002921368468) true = box27686_28_gram1933_right := by decide +kernel

theorem box27686_28_gram1934_run : box27686_28_gram1933_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1933_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1933_left

def box27686_28_gram1934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1933_left 0 0 1 10 (164053118406456) false).map Grid.toRows)
def box27686_28_gram1934_left : Option (Grid 12) := box27686_28_gram1934_leftRows.map Grid.ofRows
theorem box27686_28_gram1934_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1933_left 0 0 1 10 (164053118406456) false = box27686_28_gram1934_left := by decide +kernel

def box27686_28_gram1934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1933_left 0 0 1 10 (164053118406456) true).map Grid.toRows)
def box27686_28_gram1934_right : Option (Grid 12) := box27686_28_gram1934_rightRows.map Grid.ofRows
theorem box27686_28_gram1934_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1933_left 0 0 1 10 (164053118406456) true = box27686_28_gram1934_right := by decide +kernel

theorem box27686_28_gram1935_run : box27686_28_gram1934_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1934_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1934_left

def box27686_28_gram1935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1934_left 0 0 1 7 (-73213142929832) false).map Grid.toRows)
def box27686_28_gram1935_left : Option (Grid 12) := box27686_28_gram1935_leftRows.map Grid.ofRows
theorem box27686_28_gram1935_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1934_left 0 0 1 7 (-73213142929832) false = box27686_28_gram1935_left := by decide +kernel

def box27686_28_gram1935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1934_left 0 0 1 7 (-73213142929832) true).map Grid.toRows)
def box27686_28_gram1935_right : Option (Grid 12) := box27686_28_gram1935_rightRows.map Grid.ofRows
theorem box27686_28_gram1935_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1934_left 0 0 1 7 (-73213142929832) true = box27686_28_gram1935_right := by decide +kernel

theorem box27686_28_gram1936_run : box27686_28_gram1935_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1935_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1935_left

def box27686_28_gram1936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1935_left 0 0 3 7 (44479290965040) false).map Grid.toRows)
def box27686_28_gram1936_left : Option (Grid 12) := box27686_28_gram1936_leftRows.map Grid.ofRows
theorem box27686_28_gram1936_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1935_left 0 0 3 7 (44479290965040) false = box27686_28_gram1936_left := by decide +kernel

def box27686_28_gram1936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1935_left 0 0 3 7 (44479290965040) true).map Grid.toRows)
def box27686_28_gram1936_right : Option (Grid 12) := box27686_28_gram1936_rightRows.map Grid.ofRows
theorem box27686_28_gram1936_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1935_left 0 0 3 7 (44479290965040) true = box27686_28_gram1936_right := by decide +kernel

theorem box27686_28_gram1937_run : box27686_28_gram1936_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1936_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1936_left

def box27686_28_gram1937_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1936_left 0 0 1 10 (141507325715165) false).map Grid.toRows)
def box27686_28_gram1937_left : Option (Grid 12) := box27686_28_gram1937_leftRows.map Grid.ofRows
theorem box27686_28_gram1937_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1936_left 0 0 1 10 (141507325715165) false = box27686_28_gram1937_left := by decide +kernel

def box27686_28_gram1937_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1936_left 0 0 1 10 (141507325715165) true).map Grid.toRows)
def box27686_28_gram1937_right : Option (Grid 12) := box27686_28_gram1937_rightRows.map Grid.ofRows
theorem box27686_28_gram1937_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1936_left 0 0 1 10 (141507325715165) true = box27686_28_gram1937_right := by decide +kernel

def box27686_28_gram1938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1937_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471))).map Grid.toRows)
def box27686_28_gram1938_run0 : Option (Grid 12) := box27686_28_gram1938_run0Rows.map Grid.ofRows
theorem box27686_28_gram1938_run0_eq : (box27686_28_gram1937_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471)) = box27686_28_gram1938_run0 := by decide +kernel

theorem box27686_28_gram1938_run : box27686_28_gram1937_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471) = box27686_28_gram1938_run0 :=
  box27686_28_gram1938_run0_eq

def box27686_28_gram1938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1938_run0 0 0 1 7 (-95430533265393) false).map Grid.toRows)
def box27686_28_gram1938_left : Option (Grid 12) := box27686_28_gram1938_leftRows.map Grid.ofRows
theorem box27686_28_gram1938_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1938_run0 0 0 1 7 (-95430533265393) false = box27686_28_gram1938_left := by decide +kernel

def box27686_28_gram1938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1938_run0 0 0 1 7 (-95430533265393) true).map Grid.toRows)
def box27686_28_gram1938_right : Option (Grid 12) := box27686_28_gram1938_rightRows.map Grid.ofRows
theorem box27686_28_gram1938_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1938_run0 0 0 1 7 (-95430533265393) true = box27686_28_gram1938_right := by decide +kernel

def box27686_28_gram1952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1938_right.bind (run row27686Orientation.signs 2 0x95417031))).map Grid.toRows)
def box27686_28_gram1952_run0 : Option (Grid 12) := box27686_28_gram1952_run0Rows.map Grid.ofRows
theorem box27686_28_gram1952_run0_eq : (box27686_28_gram1938_right.bind (run row27686Orientation.signs 2 0x95417031)) = box27686_28_gram1952_run0 := by decide +kernel

theorem box27686_28_gram1952_run : box27686_28_gram1938_right.bind (run row27686Orientation.signs 2 0x95417031) = box27686_28_gram1952_run0 :=
  box27686_28_gram1952_run0_eq

def box27686_28_gram1952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1952_run0 0 0 3 7 (32717475763326) false).map Grid.toRows)
def box27686_28_gram1952_left : Option (Grid 12) := box27686_28_gram1952_leftRows.map Grid.ofRows
theorem box27686_28_gram1952_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1952_run0 0 0 3 7 (32717475763326) false = box27686_28_gram1952_left := by decide +kernel

def box27686_28_gram1952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1952_run0 0 0 3 7 (32717475763326) true).map Grid.toRows)
def box27686_28_gram1952_right : Option (Grid 12) := box27686_28_gram1952_rightRows.map Grid.ofRows
theorem box27686_28_gram1952_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1952_run0 0 0 3 7 (32717475763326) true = box27686_28_gram1952_right := by decide +kernel

def box27686_28_gram1979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1937_right.bind (run row27686Orientation.signs 3 0x43a7a471a351))).map Grid.toRows)
def box27686_28_gram1979_run0 : Option (Grid 12) := box27686_28_gram1979_run0Rows.map Grid.ofRows
theorem box27686_28_gram1979_run0_eq : (box27686_28_gram1937_right.bind (run row27686Orientation.signs 3 0x43a7a471a351)) = box27686_28_gram1979_run0 := by decide +kernel

theorem box27686_28_gram1979_run : box27686_28_gram1937_right.bind (run row27686Orientation.signs 3 0x43a7a471a351) = box27686_28_gram1979_run0 :=
  box27686_28_gram1979_run0_eq

def box27686_28_gram1979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1979_run0 0 0 1 7 (-95430533265393) false).map Grid.toRows)
def box27686_28_gram1979_left : Option (Grid 12) := box27686_28_gram1979_leftRows.map Grid.ofRows
theorem box27686_28_gram1979_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1979_run0 0 0 1 7 (-95430533265393) false = box27686_28_gram1979_left := by decide +kernel

def box27686_28_gram1979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1979_run0 0 0 1 7 (-95430533265393) true).map Grid.toRows)
def box27686_28_gram1979_right : Option (Grid 12) := box27686_28_gram1979_rightRows.map Grid.ofRows
theorem box27686_28_gram1979_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1979_run0 0 0 1 7 (-95430533265393) true = box27686_28_gram1979_right := by decide +kernel

def box27686_28_gram1980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1979_left.bind (run row27686Orientation.signs 5 0x97419541917375a154a1))).map Grid.toRows)
def box27686_28_gram1980_run0 : Option (Grid 12) := box27686_28_gram1980_run0Rows.map Grid.ofRows
theorem box27686_28_gram1980_run0_eq : (box27686_28_gram1979_left.bind (run row27686Orientation.signs 5 0x97419541917375a154a1)) = box27686_28_gram1980_run0 := by decide +kernel

theorem box27686_28_gram1980_run : box27686_28_gram1979_left.bind (run row27686Orientation.signs 5 0x97419541917375a154a1) = box27686_28_gram1980_run0 :=
  box27686_28_gram1980_run0_eq

def box27686_28_gram1980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1980_run0 0 0 3 7 (32717475763326) false).map Grid.toRows)
def box27686_28_gram1980_left : Option (Grid 12) := box27686_28_gram1980_leftRows.map Grid.ofRows
theorem box27686_28_gram1980_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1980_run0 0 0 3 7 (32717475763326) false = box27686_28_gram1980_left := by decide +kernel

def box27686_28_gram1980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1980_run0 0 0 3 7 (32717475763326) true).map Grid.toRows)
def box27686_28_gram1980_right : Option (Grid 12) := box27686_28_gram1980_rightRows.map Grid.ofRows
theorem box27686_28_gram1980_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1980_run0 0 0 3 7 (32717475763326) true = box27686_28_gram1980_right := by decide +kernel

def box27686_28_gram2009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1979_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_28_gram2009_run0 : Option (Grid 12) := box27686_28_gram2009_run0Rows.map Grid.ofRows
theorem box27686_28_gram2009_run0_eq : (box27686_28_gram1979_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_28_gram2009_run0 := by decide +kernel

theorem box27686_28_gram2009_run : box27686_28_gram1979_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_28_gram2009_run0 :=
  box27686_28_gram2009_run0_eq

def box27686_28_gram2009_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2009_run0 0 0 3 7 (32717475763326) false).map Grid.toRows)
def box27686_28_gram2009_left : Option (Grid 12) := box27686_28_gram2009_leftRows.map Grid.ofRows
theorem box27686_28_gram2009_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2009_run0 0 0 3 7 (32717475763326) false = box27686_28_gram2009_left := by decide +kernel

def box27686_28_gram2009_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2009_run0 0 0 3 7 (32717475763326) true).map Grid.toRows)
def box27686_28_gram2009_right : Option (Grid 12) := box27686_28_gram2009_rightRows.map Grid.ofRows
theorem box27686_28_gram2009_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2009_run0 0 0 3 7 (32717475763326) true = box27686_28_gram2009_right := by decide +kernel

theorem box27686_28_gram2046_run : box27686_28_gram1936_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1936_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1936_right

def box27686_28_gram2046_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1936_right 0 0 1 10 (141507325715165) false).map Grid.toRows)
def box27686_28_gram2046_left : Option (Grid 12) := box27686_28_gram2046_leftRows.map Grid.ofRows
theorem box27686_28_gram2046_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1936_right 0 0 1 10 (141507325715165) false = box27686_28_gram2046_left := by decide +kernel

def box27686_28_gram2046_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1936_right 0 0 1 10 (141507325715165) true).map Grid.toRows)
def box27686_28_gram2046_right : Option (Grid 12) := box27686_28_gram2046_rightRows.map Grid.ofRows
theorem box27686_28_gram2046_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1936_right 0 0 1 10 (141507325715165) true = box27686_28_gram2046_right := by decide +kernel

def box27686_28_gram2047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2046_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
def box27686_28_gram2047_run0 : Option (Grid 12) := box27686_28_gram2047_run0Rows.map Grid.ofRows
theorem box27686_28_gram2047_run0_eq : (box27686_28_gram2046_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_28_gram2047_run0 := by decide +kernel

theorem box27686_28_gram2047_run : box27686_28_gram2046_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_28_gram2047_run0 :=
  box27686_28_gram2047_run0_eq

def box27686_28_gram2047_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2047_run0 0 0 1 7 (-95430533265393) false).map Grid.toRows)
def box27686_28_gram2047_left : Option (Grid 12) := box27686_28_gram2047_leftRows.map Grid.ofRows
theorem box27686_28_gram2047_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2047_run0 0 0 1 7 (-95430533265393) false = box27686_28_gram2047_left := by decide +kernel

def box27686_28_gram2047_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2047_run0 0 0 1 7 (-95430533265393) true).map Grid.toRows)
def box27686_28_gram2047_right : Option (Grid 12) := box27686_28_gram2047_rightRows.map Grid.ofRows
theorem box27686_28_gram2047_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2047_run0 0 0 1 7 (-95430533265393) true = box27686_28_gram2047_right := by decide +kernel

def box27686_28_gram2063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2047_right.bind (run row27686Orientation.signs 3 0xa941954175a1))).map Grid.toRows)
def box27686_28_gram2063_run0 : Option (Grid 12) := box27686_28_gram2063_run0Rows.map Grid.ofRows
theorem box27686_28_gram2063_run0_eq : (box27686_28_gram2047_right.bind (run row27686Orientation.signs 3 0xa941954175a1)) = box27686_28_gram2063_run0 := by decide +kernel

theorem box27686_28_gram2063_run : box27686_28_gram2047_right.bind (run row27686Orientation.signs 3 0xa941954175a1) = box27686_28_gram2063_run0 :=
  box27686_28_gram2063_run0_eq

def box27686_28_gram2063_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2063_run0 0 0 3 7 (56241106166754) false).map Grid.toRows)
def box27686_28_gram2063_left : Option (Grid 12) := box27686_28_gram2063_leftRows.map Grid.ofRows
theorem box27686_28_gram2063_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2063_run0 0 0 3 7 (56241106166754) false = box27686_28_gram2063_left := by decide +kernel

def box27686_28_gram2063_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2063_run0 0 0 3 7 (56241106166754) true).map Grid.toRows)
def box27686_28_gram2063_right : Option (Grid 12) := box27686_28_gram2063_rightRows.map Grid.ofRows
theorem box27686_28_gram2063_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2063_run0 0 0 3 7 (56241106166754) true = box27686_28_gram2063_right := by decide +kernel

theorem box27686_28_gram2098_run : box27686_28_gram2046_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2046_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2046_right

def box27686_28_gram2098_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2046_right 0 0 1 7 (-95430533265393) false).map Grid.toRows)
def box27686_28_gram2098_left : Option (Grid 12) := box27686_28_gram2098_leftRows.map Grid.ofRows
theorem box27686_28_gram2098_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2046_right 0 0 1 7 (-95430533265393) false = box27686_28_gram2098_left := by decide +kernel

def box27686_28_gram2098_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2046_right 0 0 1 7 (-95430533265393) true).map Grid.toRows)
def box27686_28_gram2098_right : Option (Grid 12) := box27686_28_gram2098_rightRows.map Grid.ofRows
theorem box27686_28_gram2098_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2046_right 0 0 1 7 (-95430533265393) true = box27686_28_gram2098_right := by decide +kernel

def box27686_28_gram2110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2098_right.bind (run row27686Orientation.signs 1 0x9731))).map Grid.toRows)
def box27686_28_gram2110_run0 : Option (Grid 12) := box27686_28_gram2110_run0Rows.map Grid.ofRows
theorem box27686_28_gram2110_run0_eq : (box27686_28_gram2098_right.bind (run row27686Orientation.signs 1 0x9731)) = box27686_28_gram2110_run0 := by decide +kernel

theorem box27686_28_gram2110_run : box27686_28_gram2098_right.bind (run row27686Orientation.signs 1 0x9731) = box27686_28_gram2110_run0 :=
  box27686_28_gram2110_run0_eq

def box27686_28_gram2110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2110_run0 0 0 3 7 (56241106166754) false).map Grid.toRows)
def box27686_28_gram2110_left : Option (Grid 12) := box27686_28_gram2110_leftRows.map Grid.ofRows
theorem box27686_28_gram2110_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2110_run0 0 0 3 7 (56241106166754) false = box27686_28_gram2110_left := by decide +kernel

def box27686_28_gram2110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2110_run0 0 0 3 7 (56241106166754) true).map Grid.toRows)
def box27686_28_gram2110_right : Option (Grid 12) := box27686_28_gram2110_rightRows.map Grid.ofRows
theorem box27686_28_gram2110_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2110_run0 0 0 3 7 (56241106166754) true = box27686_28_gram2110_right := by decide +kernel

theorem box27686_28_gram2149_run : box27686_28_gram1935_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1935_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1935_right

def box27686_28_gram2149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1935_right 0 0 3 7 (44479290965040) false).map Grid.toRows)
def box27686_28_gram2149_left : Option (Grid 12) := box27686_28_gram2149_leftRows.map Grid.ofRows
theorem box27686_28_gram2149_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1935_right 0 0 3 7 (44479290965040) false = box27686_28_gram2149_left := by decide +kernel

def box27686_28_gram2149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1935_right 0 0 3 7 (44479290965040) true).map Grid.toRows)
def box27686_28_gram2149_right : Option (Grid 12) := box27686_28_gram2149_rightRows.map Grid.ofRows
theorem box27686_28_gram2149_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1935_right 0 0 3 7 (44479290965040) true = box27686_28_gram2149_right := by decide +kernel

def box27686_28_gram2150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2149_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_28_gram2150_run0 : Option (Grid 12) := box27686_28_gram2150_run0Rows.map Grid.ofRows
theorem box27686_28_gram2150_run0_eq : (box27686_28_gram2149_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_28_gram2150_run0 := by decide +kernel

theorem box27686_28_gram2150_run : box27686_28_gram2149_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_28_gram2150_run0 :=
  box27686_28_gram2150_run0_eq

def box27686_28_gram2150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2150_run0 0 0 1 10 (141507325715165) false).map Grid.toRows)
def box27686_28_gram2150_left : Option (Grid 12) := box27686_28_gram2150_leftRows.map Grid.ofRows
theorem box27686_28_gram2150_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2150_run0 0 0 1 10 (141507325715165) false = box27686_28_gram2150_left := by decide +kernel

def box27686_28_gram2150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2150_run0 0 0 1 10 (141507325715165) true).map Grid.toRows)
def box27686_28_gram2150_right : Option (Grid 12) := box27686_28_gram2150_rightRows.map Grid.ofRows
theorem box27686_28_gram2150_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2150_run0 0 0 1 10 (141507325715165) true = box27686_28_gram2150_right := by decide +kernel

theorem box27686_28_gram2151_run : box27686_28_gram2150_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2150_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2150_left

def box27686_28_gram2151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2150_left 0 0 1 7 (-50995752594271) false).map Grid.toRows)
def box27686_28_gram2151_left : Option (Grid 12) := box27686_28_gram2151_leftRows.map Grid.ofRows
theorem box27686_28_gram2151_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2150_left 0 0 1 7 (-50995752594271) false = box27686_28_gram2151_left := by decide +kernel

def box27686_28_gram2151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2150_left 0 0 1 7 (-50995752594271) true).map Grid.toRows)
def box27686_28_gram2151_right : Option (Grid 12) := box27686_28_gram2151_rightRows.map Grid.ofRows
theorem box27686_28_gram2151_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2150_left 0 0 1 7 (-50995752594271) true = box27686_28_gram2151_right := by decide +kernel

def box27686_28_gram2152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2151_left.bind (run row27686Orientation.signs 4 0xa94143a7a471a371))).map Grid.toRows)
def box27686_28_gram2152_run0 : Option (Grid 12) := box27686_28_gram2152_run0Rows.map Grid.ofRows
theorem box27686_28_gram2152_run0_eq : (box27686_28_gram2151_left.bind (run row27686Orientation.signs 4 0xa94143a7a471a371)) = box27686_28_gram2152_run0 := by decide +kernel

theorem box27686_28_gram2152_run : box27686_28_gram2151_left.bind (run row27686Orientation.signs 4 0xa94143a7a471a371) = box27686_28_gram2152_run0 :=
  box27686_28_gram2152_run0_eq

def box27686_28_gram2152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2152_run0 0 0 3 7 (32717475763326) false).map Grid.toRows)
def box27686_28_gram2152_left : Option (Grid 12) := box27686_28_gram2152_leftRows.map Grid.ofRows
theorem box27686_28_gram2152_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2152_run0 0 0 3 7 (32717475763326) false = box27686_28_gram2152_left := by decide +kernel

def box27686_28_gram2152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2152_run0 0 0 3 7 (32717475763326) true).map Grid.toRows)
def box27686_28_gram2152_right : Option (Grid 12) := box27686_28_gram2152_rightRows.map Grid.ofRows
theorem box27686_28_gram2152_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2152_run0 0 0 3 7 (32717475763326) true = box27686_28_gram2152_right := by decide +kernel

theorem box27686_28_gram2153_run : box27686_28_gram2152_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2152_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2152_left

def box27686_28_gram2153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2152_left 0 0 1 10 (130234429369519) false).map Grid.toRows)
def box27686_28_gram2153_left : Option (Grid 12) := box27686_28_gram2153_leftRows.map Grid.ofRows
theorem box27686_28_gram2153_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2152_left 0 0 1 10 (130234429369519) false = box27686_28_gram2153_left := by decide +kernel

def box27686_28_gram2153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2152_left 0 0 1 10 (130234429369519) true).map Grid.toRows)
def box27686_28_gram2153_right : Option (Grid 12) := box27686_28_gram2153_rightRows.map Grid.ofRows
theorem box27686_28_gram2153_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2152_left 0 0 1 10 (130234429369519) true = box27686_28_gram2153_right := by decide +kernel

def box27686_28_gram2161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2153_right.bind (run row27686Orientation.signs 6 0x321021733210217375a12130))).map Grid.toRows)
def box27686_28_gram2161_run0 : Option (Grid 12) := box27686_28_gram2161_run0Rows.map Grid.ofRows
theorem box27686_28_gram2161_run0_eq : (box27686_28_gram2153_right.bind (run row27686Orientation.signs 6 0x321021733210217375a12130)) = box27686_28_gram2161_run0 := by decide +kernel

theorem box27686_28_gram2161_run : box27686_28_gram2153_right.bind (run row27686Orientation.signs 6 0x321021733210217375a12130) = box27686_28_gram2161_run0 :=
  box27686_28_gram2161_run0_eq

def box27686_28_gram2161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2161_run0 0 0 1 7 (-62104447762052) false).map Grid.toRows)
def box27686_28_gram2161_left : Option (Grid 12) := box27686_28_gram2161_leftRows.map Grid.ofRows
theorem box27686_28_gram2161_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2161_run0 0 0 1 7 (-62104447762052) false = box27686_28_gram2161_left := by decide +kernel

def box27686_28_gram2161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2161_run0 0 0 1 7 (-62104447762052) true).map Grid.toRows)
def box27686_28_gram2161_right : Option (Grid 12) := box27686_28_gram2161_rightRows.map Grid.ofRows
theorem box27686_28_gram2161_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2161_run0 0 0 1 7 (-62104447762052) true = box27686_28_gram2161_right := by decide +kernel

theorem box27686_28_gram2176_run : box27686_28_gram2152_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2152_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2152_right

def box27686_28_gram2176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2152_right 0 0 1 10 (130234429369519) false).map Grid.toRows)
def box27686_28_gram2176_left : Option (Grid 12) := box27686_28_gram2176_leftRows.map Grid.ofRows
theorem box27686_28_gram2176_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2152_right 0 0 1 10 (130234429369519) false = box27686_28_gram2176_left := by decide +kernel

def box27686_28_gram2176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2152_right 0 0 1 10 (130234429369519) true).map Grid.toRows)
def box27686_28_gram2176_right : Option (Grid 12) := box27686_28_gram2176_rightRows.map Grid.ofRows
theorem box27686_28_gram2176_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2152_right 0 0 1 10 (130234429369519) true = box27686_28_gram2176_right := by decide +kernel

def box27686_28_gram2199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2151_right.bind (run row27686Orientation.signs 12 0x63203210217321303210217353712130607275a1a4717031))).map Grid.toRows)
def box27686_28_gram2199_run0 : Option (Grid 12) := box27686_28_gram2199_run0Rows.map Grid.ofRows
theorem box27686_28_gram2199_run0_eq : (box27686_28_gram2151_right.bind (run row27686Orientation.signs 12 0x63203210217321303210217353712130607275a1a4717031)) = box27686_28_gram2199_run0 := by decide +kernel

theorem box27686_28_gram2199_run : box27686_28_gram2151_right.bind (run row27686Orientation.signs 12 0x63203210217321303210217353712130607275a1a4717031) = box27686_28_gram2199_run0 :=
  box27686_28_gram2199_run0_eq

def box27686_28_gram2199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2199_run0 0 0 3 7 (32717475763326) false).map Grid.toRows)
def box27686_28_gram2199_left : Option (Grid 12) := box27686_28_gram2199_leftRows.map Grid.ofRows
theorem box27686_28_gram2199_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2199_run0 0 0 3 7 (32717475763326) false = box27686_28_gram2199_left := by decide +kernel

def box27686_28_gram2199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2199_run0 0 0 3 7 (32717475763326) true).map Grid.toRows)
def box27686_28_gram2199_right : Option (Grid 12) := box27686_28_gram2199_rightRows.map Grid.ofRows
theorem box27686_28_gram2199_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2199_run0 0 0 3 7 (32717475763326) true = box27686_28_gram2199_right := by decide +kernel

def box27686_28_gram2200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2199_left.bind (run row27686Orientation.signs 8 0x765361522130321052732173a3712130))).map Grid.toRows)
def box27686_28_gram2200_run0 : Option (Grid 12) := box27686_28_gram2200_run0Rows.map Grid.ofRows
theorem box27686_28_gram2200_run0_eq : (box27686_28_gram2199_left.bind (run row27686Orientation.signs 8 0x765361522130321052732173a3712130)) = box27686_28_gram2200_run0 := by decide +kernel

theorem box27686_28_gram2200_run : box27686_28_gram2199_left.bind (run row27686Orientation.signs 8 0x765361522130321052732173a3712130) = box27686_28_gram2200_run0 :=
  box27686_28_gram2200_run0_eq

def box27686_28_gram2200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2200_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
def box27686_28_gram2200_left : Option (Grid 12) := box27686_28_gram2200_leftRows.map Grid.ofRows
theorem box27686_28_gram2200_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2200_run0 0 0 1 10 (130234429369519) false = box27686_28_gram2200_left := by decide +kernel

def box27686_28_gram2200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2200_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
def box27686_28_gram2200_right : Option (Grid 12) := box27686_28_gram2200_rightRows.map Grid.ofRows
theorem box27686_28_gram2200_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2200_run0 0 0 1 10 (130234429369519) true = box27686_28_gram2200_right := by decide +kernel

def box27686_28_gram2227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2199_right.bind (run row27686Orientation.signs 24 0xa6537653635221303210a2735273217321303210217321303210217321303210217321303210213032102173a974a371))).map Grid.toRows)
def box27686_28_gram2227_run0 : Option (Grid 12) := box27686_28_gram2227_run0Rows.map Grid.ofRows
theorem box27686_28_gram2227_run0_eq : (box27686_28_gram2199_right.bind (run row27686Orientation.signs 24 0xa6537653635221303210a2735273217321303210217321303210217321303210217321303210213032102173a974a371)) = box27686_28_gram2227_run0 := by decide +kernel

theorem box27686_28_gram2227_run : box27686_28_gram2199_right.bind (run row27686Orientation.signs 24 0xa6537653635221303210a2735273217321303210217321303210217321303210217321303210213032102173a974a371) = box27686_28_gram2227_run0 :=
  box27686_28_gram2227_run0_eq

def box27686_28_gram2227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2227_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
def box27686_28_gram2227_left : Option (Grid 12) := box27686_28_gram2227_leftRows.map Grid.ofRows
theorem box27686_28_gram2227_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2227_run0 0 0 1 10 (130234429369519) false = box27686_28_gram2227_left := by decide +kernel

def box27686_28_gram2227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2227_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
def box27686_28_gram2227_right : Option (Grid 12) := box27686_28_gram2227_rightRows.map Grid.ofRows
theorem box27686_28_gram2227_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2227_run0 0 0 1 10 (130234429369519) true = box27686_28_gram2227_right := by decide +kernel

theorem box27686_28_gram2260_run : box27686_28_gram2150_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2150_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2150_right

def box27686_28_gram2260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2150_right 0 0 1 7 (-50995752594271) false).map Grid.toRows)
def box27686_28_gram2260_left : Option (Grid 12) := box27686_28_gram2260_leftRows.map Grid.ofRows
theorem box27686_28_gram2260_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2150_right 0 0 1 7 (-50995752594271) false = box27686_28_gram2260_left := by decide +kernel

def box27686_28_gram2260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2150_right 0 0 1 7 (-50995752594271) true).map Grid.toRows)
def box27686_28_gram2260_right : Option (Grid 12) := box27686_28_gram2260_rightRows.map Grid.ofRows
theorem box27686_28_gram2260_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2150_right 0 0 1 7 (-50995752594271) true = box27686_28_gram2260_right := by decide +kernel

def box27686_28_gram2261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2260_left.bind (run row27686Orientation.signs 3 0x923095415471))).map Grid.toRows)
def box27686_28_gram2261_run0 : Option (Grid 12) := box27686_28_gram2261_run0Rows.map Grid.ofRows
theorem box27686_28_gram2261_run0_eq : (box27686_28_gram2260_left.bind (run row27686Orientation.signs 3 0x923095415471)) = box27686_28_gram2261_run0 := by decide +kernel

theorem box27686_28_gram2261_run : box27686_28_gram2260_left.bind (run row27686Orientation.signs 3 0x923095415471) = box27686_28_gram2261_run0 :=
  box27686_28_gram2261_run0_eq

def box27686_28_gram2261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2261_run0 0 0 3 7 (32717475763326) false).map Grid.toRows)
def box27686_28_gram2261_left : Option (Grid 12) := box27686_28_gram2261_leftRows.map Grid.ofRows
theorem box27686_28_gram2261_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2261_run0 0 0 3 7 (32717475763326) false = box27686_28_gram2261_left := by decide +kernel

def box27686_28_gram2261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2261_run0 0 0 3 7 (32717475763326) true).map Grid.toRows)
def box27686_28_gram2261_right : Option (Grid 12) := box27686_28_gram2261_rightRows.map Grid.ofRows
theorem box27686_28_gram2261_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2261_run0 0 0 3 7 (32717475763326) true = box27686_28_gram2261_right := by decide +kernel

def box27686_28_gram2273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2261_right.bind (run row27686Orientation.signs 1 0xa371))).map Grid.toRows)
def box27686_28_gram2273_run0 : Option (Grid 12) := box27686_28_gram2273_run0Rows.map Grid.ofRows
theorem box27686_28_gram2273_run0_eq : (box27686_28_gram2261_right.bind (run row27686Orientation.signs 1 0xa371)) = box27686_28_gram2273_run0 := by decide +kernel

theorem box27686_28_gram2273_run : box27686_28_gram2261_right.bind (run row27686Orientation.signs 1 0xa371) = box27686_28_gram2273_run0 :=
  box27686_28_gram2273_run0_eq

def box27686_28_gram2273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2273_run0 0 0 1 10 (152780222060810) false).map Grid.toRows)
def box27686_28_gram2273_left : Option (Grid 12) := box27686_28_gram2273_leftRows.map Grid.ofRows
theorem box27686_28_gram2273_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2273_run0 0 0 1 10 (152780222060810) false = box27686_28_gram2273_left := by decide +kernel

def box27686_28_gram2273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2273_run0 0 0 1 10 (152780222060810) true).map Grid.toRows)
def box27686_28_gram2273_right : Option (Grid 12) := box27686_28_gram2273_rightRows.map Grid.ofRows
theorem box27686_28_gram2273_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2273_run0 0 0 1 10 (152780222060810) true = box27686_28_gram2273_right := by decide +kernel

theorem box27686_28_gram2303_run : box27686_28_gram2149_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2149_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2149_right

def box27686_28_gram2303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2149_right 0 0 1 10 (141507325715165) false).map Grid.toRows)
def box27686_28_gram2303_left : Option (Grid 12) := box27686_28_gram2303_leftRows.map Grid.ofRows
theorem box27686_28_gram2303_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2149_right 0 0 1 10 (141507325715165) false = box27686_28_gram2303_left := by decide +kernel

def box27686_28_gram2303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2149_right 0 0 1 10 (141507325715165) true).map Grid.toRows)
def box27686_28_gram2303_right : Option (Grid 12) := box27686_28_gram2303_rightRows.map Grid.ofRows
theorem box27686_28_gram2303_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2149_right 0 0 1 10 (141507325715165) true = box27686_28_gram2303_right := by decide +kernel

theorem box27686_28_gram2304_run : box27686_28_gram2303_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2303_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2303_left

def box27686_28_gram2304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2303_left 0 0 1 7 (-50995752594271) false).map Grid.toRows)
def box27686_28_gram2304_left : Option (Grid 12) := box27686_28_gram2304_leftRows.map Grid.ofRows
theorem box27686_28_gram2304_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2303_left 0 0 1 7 (-50995752594271) false = box27686_28_gram2304_left := by decide +kernel

def box27686_28_gram2304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2303_left 0 0 1 7 (-50995752594271) true).map Grid.toRows)
def box27686_28_gram2304_right : Option (Grid 12) := box27686_28_gram2304_rightRows.map Grid.ofRows
theorem box27686_28_gram2304_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2303_left 0 0 1 7 (-50995752594271) true = box27686_28_gram2304_right := by decide +kernel

theorem box27686_28_gram2305_run : box27686_28_gram2304_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2304_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2304_left

def box27686_28_gram2305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2304_left 0 0 3 7 (56241106166754) false).map Grid.toRows)
def box27686_28_gram2305_left : Option (Grid 12) := box27686_28_gram2305_leftRows.map Grid.ofRows
theorem box27686_28_gram2305_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2304_left 0 0 3 7 (56241106166754) false = box27686_28_gram2305_left := by decide +kernel

def box27686_28_gram2305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2304_left 0 0 3 7 (56241106166754) true).map Grid.toRows)
def box27686_28_gram2305_right : Option (Grid 12) := box27686_28_gram2305_rightRows.map Grid.ofRows
theorem box27686_28_gram2305_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2304_left 0 0 3 7 (56241106166754) true = box27686_28_gram2305_right := by decide +kernel

def box27686_28_gram2346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2304_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_28_gram2346_run0 : Option (Grid 12) := box27686_28_gram2346_run0Rows.map Grid.ofRows
theorem box27686_28_gram2346_run0_eq : (box27686_28_gram2304_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_28_gram2346_run0 := by decide +kernel

theorem box27686_28_gram2346_run : box27686_28_gram2304_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_28_gram2346_run0 :=
  box27686_28_gram2346_run0_eq

def box27686_28_gram2346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2346_run0 0 0 3 7 (56241106166754) false).map Grid.toRows)
def box27686_28_gram2346_left : Option (Grid 12) := box27686_28_gram2346_leftRows.map Grid.ofRows
theorem box27686_28_gram2346_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2346_run0 0 0 3 7 (56241106166754) false = box27686_28_gram2346_left := by decide +kernel

def box27686_28_gram2346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2346_run0 0 0 3 7 (56241106166754) true).map Grid.toRows)
def box27686_28_gram2346_right : Option (Grid 12) := box27686_28_gram2346_rightRows.map Grid.ofRows
theorem box27686_28_gram2346_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2346_run0 0 0 3 7 (56241106166754) true = box27686_28_gram2346_right := by decide +kernel

def box27686_28_gram2347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2346_left.bind (run row27686Orientation.signs 5 0x63723210217392302130))).map Grid.toRows)
def box27686_28_gram2347_run0 : Option (Grid 12) := box27686_28_gram2347_run0Rows.map Grid.ofRows
theorem box27686_28_gram2347_run0_eq : (box27686_28_gram2346_left.bind (run row27686Orientation.signs 5 0x63723210217392302130)) = box27686_28_gram2347_run0 := by decide +kernel

theorem box27686_28_gram2347_run : box27686_28_gram2346_left.bind (run row27686Orientation.signs 5 0x63723210217392302130) = box27686_28_gram2347_run0 :=
  box27686_28_gram2347_run0_eq

def box27686_28_gram2347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2347_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
def box27686_28_gram2347_left : Option (Grid 12) := box27686_28_gram2347_leftRows.map Grid.ofRows
theorem box27686_28_gram2347_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2347_run0 0 0 1 10 (130234429369519) false = box27686_28_gram2347_left := by decide +kernel

def box27686_28_gram2347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2347_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
def box27686_28_gram2347_right : Option (Grid 12) := box27686_28_gram2347_rightRows.map Grid.ofRows
theorem box27686_28_gram2347_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2347_run0 0 0 1 10 (130234429369519) true = box27686_28_gram2347_right := by decide +kernel

def box27686_28_gram2386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2346_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
def box27686_28_gram2386_run0 : Option (Grid 12) := box27686_28_gram2386_run0Rows.map Grid.ofRows
theorem box27686_28_gram2386_run0_eq : (box27686_28_gram2346_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_28_gram2386_run0 := by decide +kernel

theorem box27686_28_gram2386_run : box27686_28_gram2346_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_28_gram2386_run0 :=
  box27686_28_gram2386_run0_eq

def box27686_28_gram2386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2386_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
def box27686_28_gram2386_left : Option (Grid 12) := box27686_28_gram2386_leftRows.map Grid.ofRows
theorem box27686_28_gram2386_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2386_run0 0 0 1 10 (130234429369519) false = box27686_28_gram2386_left := by decide +kernel

def box27686_28_gram2386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2386_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
def box27686_28_gram2386_right : Option (Grid 12) := box27686_28_gram2386_rightRows.map Grid.ofRows
theorem box27686_28_gram2386_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2386_run0 0 0 1 10 (130234429369519) true = box27686_28_gram2386_right := by decide +kernel

theorem box27686_28_gram2415_run : box27686_28_gram2303_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2303_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2303_right

def box27686_28_gram2415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2303_right 0 0 1 7 (-50995752594271) false).map Grid.toRows)
def box27686_28_gram2415_left : Option (Grid 12) := box27686_28_gram2415_leftRows.map Grid.ofRows
theorem box27686_28_gram2415_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2303_right 0 0 1 7 (-50995752594271) false = box27686_28_gram2415_left := by decide +kernel

def box27686_28_gram2415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2303_right 0 0 1 7 (-50995752594271) true).map Grid.toRows)
def box27686_28_gram2415_right : Option (Grid 12) := box27686_28_gram2415_rightRows.map Grid.ofRows
theorem box27686_28_gram2415_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2303_right 0 0 1 7 (-50995752594271) true = box27686_28_gram2415_right := by decide +kernel

def box27686_28_gram2416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2415_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_28_gram2416_run0 : Option (Grid 12) := box27686_28_gram2416_run0Rows.map Grid.ofRows
theorem box27686_28_gram2416_run0_eq : (box27686_28_gram2415_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_28_gram2416_run0 := by decide +kernel

theorem box27686_28_gram2416_run : box27686_28_gram2415_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_28_gram2416_run0 :=
  box27686_28_gram2416_run0_eq

def box27686_28_gram2416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2416_run0 0 0 3 7 (56241106166754) false).map Grid.toRows)
def box27686_28_gram2416_left : Option (Grid 12) := box27686_28_gram2416_leftRows.map Grid.ofRows
theorem box27686_28_gram2416_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2416_run0 0 0 3 7 (56241106166754) false = box27686_28_gram2416_left := by decide +kernel

def box27686_28_gram2416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2416_run0 0 0 3 7 (56241106166754) true).map Grid.toRows)
def box27686_28_gram2416_right : Option (Grid 12) := box27686_28_gram2416_rightRows.map Grid.ofRows
theorem box27686_28_gram2416_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2416_run0 0 0 3 7 (56241106166754) true = box27686_28_gram2416_right := by decide +kernel

theorem box27686_28_gram2417_run : box27686_28_gram2416_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2416_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2416_left

def box27686_28_gram2417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2416_left 0 0 1 10 (152780222060810) false).map Grid.toRows)
def box27686_28_gram2417_left : Option (Grid 12) := box27686_28_gram2417_leftRows.map Grid.ofRows
theorem box27686_28_gram2417_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2416_left 0 0 1 10 (152780222060810) false = box27686_28_gram2417_left := by decide +kernel

def box27686_28_gram2417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2416_left 0 0 1 10 (152780222060810) true).map Grid.toRows)
def box27686_28_gram2417_right : Option (Grid 12) := box27686_28_gram2417_rightRows.map Grid.ofRows
theorem box27686_28_gram2417_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2416_left 0 0 1 10 (152780222060810) true = box27686_28_gram2417_right := by decide +kernel

def box27686_28_gram2440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2416_right.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
def box27686_28_gram2440_run0 : Option (Grid 12) := box27686_28_gram2440_run0Rows.map Grid.ofRows
theorem box27686_28_gram2440_run0_eq : (box27686_28_gram2416_right.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_28_gram2440_run0 := by decide +kernel

theorem box27686_28_gram2440_run : box27686_28_gram2416_right.bind (run row27686Orientation.signs 2 0x92303270) = box27686_28_gram2440_run0 :=
  box27686_28_gram2440_run0_eq

def box27686_28_gram2440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2440_run0 0 0 1 10 (152780222060810) false).map Grid.toRows)
def box27686_28_gram2440_left : Option (Grid 12) := box27686_28_gram2440_leftRows.map Grid.ofRows
theorem box27686_28_gram2440_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2440_run0 0 0 1 10 (152780222060810) false = box27686_28_gram2440_left := by decide +kernel

def box27686_28_gram2440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2440_run0 0 0 1 10 (152780222060810) true).map Grid.toRows)
def box27686_28_gram2440_right : Option (Grid 12) := box27686_28_gram2440_rightRows.map Grid.ofRows
theorem box27686_28_gram2440_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2440_run0 0 0 1 10 (152780222060810) true = box27686_28_gram2440_right := by decide +kernel

def box27686_28_gram2463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2415_right.bind (run row27686Orientation.signs 4 0x9230a03132707031))).map Grid.toRows)
def box27686_28_gram2463_run0 : Option (Grid 12) := box27686_28_gram2463_run0Rows.map Grid.ofRows
theorem box27686_28_gram2463_run0_eq : (box27686_28_gram2415_right.bind (run row27686Orientation.signs 4 0x9230a03132707031)) = box27686_28_gram2463_run0 := by decide +kernel

theorem box27686_28_gram2463_run : box27686_28_gram2415_right.bind (run row27686Orientation.signs 4 0x9230a03132707031) = box27686_28_gram2463_run0 :=
  box27686_28_gram2463_run0_eq

def box27686_28_gram2463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2463_run0 0 0 3 7 (56241106166754) false).map Grid.toRows)
def box27686_28_gram2463_left : Option (Grid 12) := box27686_28_gram2463_leftRows.map Grid.ofRows
theorem box27686_28_gram2463_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2463_run0 0 0 3 7 (56241106166754) false = box27686_28_gram2463_left := by decide +kernel

def box27686_28_gram2463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2463_run0 0 0 3 7 (56241106166754) true).map Grid.toRows)
def box27686_28_gram2463_right : Option (Grid 12) := box27686_28_gram2463_rightRows.map Grid.ofRows
theorem box27686_28_gram2463_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2463_run0 0 0 3 7 (56241106166754) true = box27686_28_gram2463_right := by decide +kernel

def box27686_28_gram2490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1934_right.bind (run row27686Orientation.signs 2 0x82a1a351))).map Grid.toRows)
def box27686_28_gram2490_run0 : Option (Grid 12) := box27686_28_gram2490_run0Rows.map Grid.ofRows
theorem box27686_28_gram2490_run0_eq : (box27686_28_gram1934_right.bind (run row27686Orientation.signs 2 0x82a1a351)) = box27686_28_gram2490_run0 := by decide +kernel

theorem box27686_28_gram2490_run : box27686_28_gram1934_right.bind (run row27686Orientation.signs 2 0x82a1a351) = box27686_28_gram2490_run0 :=
  box27686_28_gram2490_run0_eq

def box27686_28_gram2490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2490_run0 0 0 1 7 (-88567940663199) false).map Grid.toRows)
def box27686_28_gram2490_left : Option (Grid 12) := box27686_28_gram2490_leftRows.map Grid.ofRows
theorem box27686_28_gram2490_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2490_run0 0 0 1 7 (-88567940663199) false = box27686_28_gram2490_left := by decide +kernel

def box27686_28_gram2490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2490_run0 0 0 1 7 (-88567940663199) true).map Grid.toRows)
def box27686_28_gram2490_right : Option (Grid 12) := box27686_28_gram2490_rightRows.map Grid.ofRows
theorem box27686_28_gram2490_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2490_run0 0 0 1 7 (-88567940663199) true = box27686_28_gram2490_right := by decide +kernel

def box27686_28_gram2508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2490_right.bind (run row27686Orientation.signs 5 0x507370a2a031321075a3))).map Grid.toRows)
def box27686_28_gram2508_run0 : Option (Grid 12) := box27686_28_gram2508_run0Rows.map Grid.ofRows
theorem box27686_28_gram2508_run0_eq : (box27686_28_gram2490_right.bind (run row27686Orientation.signs 5 0x507370a2a031321075a3)) = box27686_28_gram2508_run0 := by decide +kernel

theorem box27686_28_gram2508_run : box27686_28_gram2490_right.bind (run row27686Orientation.signs 5 0x507370a2a031321075a3) = box27686_28_gram2508_run0 :=
  box27686_28_gram2508_run0_eq

def box27686_28_gram2508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2508_run0 0 0 1 10 (183957783198029) false).map Grid.toRows)
def box27686_28_gram2508_left : Option (Grid 12) := box27686_28_gram2508_leftRows.map Grid.ofRows
theorem box27686_28_gram2508_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2508_run0 0 0 1 10 (183957783198029) false = box27686_28_gram2508_left := by decide +kernel

def box27686_28_gram2508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2508_run0 0 0 1 10 (183957783198029) true).map Grid.toRows)
def box27686_28_gram2508_right : Option (Grid 12) := box27686_28_gram2508_rightRows.map Grid.ofRows
theorem box27686_28_gram2508_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2508_run0 0 0 1 10 (183957783198029) true = box27686_28_gram2508_right := by decide +kernel

def box27686_28_gram2509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2508_left.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
def box27686_28_gram2509_run0 : Option (Grid 12) := box27686_28_gram2509_run0Rows.map Grid.ofRows
theorem box27686_28_gram2509_run0_eq : (box27686_28_gram2508_left.bind (run row27686Orientation.signs 1 0x9230)) = box27686_28_gram2509_run0 := by decide +kernel

theorem box27686_28_gram2509_run : box27686_28_gram2508_left.bind (run row27686Orientation.signs 1 0x9230) = box27686_28_gram2509_run0 :=
  box27686_28_gram2509_run0_eq

def box27686_28_gram2509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2509_run0 0 0 3 7 (50820209156466) false).map Grid.toRows)
def box27686_28_gram2509_left : Option (Grid 12) := box27686_28_gram2509_leftRows.map Grid.ofRows
theorem box27686_28_gram2509_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2509_run0 0 0 3 7 (50820209156466) false = box27686_28_gram2509_left := by decide +kernel

def box27686_28_gram2509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2509_run0 0 0 3 7 (50820209156466) true).map Grid.toRows)
def box27686_28_gram2509_right : Option (Grid 12) := box27686_28_gram2509_rightRows.map Grid.ofRows
theorem box27686_28_gram2509_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2509_run0 0 0 3 7 (50820209156466) true = box27686_28_gram2509_right := by decide +kernel

theorem box27686_28_gram2523_run : box27686_28_gram1933_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1933_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1933_right

def box27686_28_gram2523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1933_right 0 0 1 10 (164053118406456) false).map Grid.toRows)
def box27686_28_gram2523_left : Option (Grid 12) := box27686_28_gram2523_leftRows.map Grid.ofRows
theorem box27686_28_gram2523_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1933_right 0 0 1 10 (164053118406456) false = box27686_28_gram2523_left := by decide +kernel

def box27686_28_gram2523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1933_right 0 0 1 10 (164053118406456) true).map Grid.toRows)
def box27686_28_gram2523_right : Option (Grid 12) := box27686_28_gram2523_rightRows.map Grid.ofRows
theorem box27686_28_gram2523_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1933_right 0 0 1 10 (164053118406456) true = box27686_28_gram2523_right := by decide +kernel

theorem box27686_28_gram2524_run : box27686_28_gram2523_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2523_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2523_left

def box27686_28_gram2524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2523_left 0 0 1 7 (-73213142929832) false).map Grid.toRows)
def box27686_28_gram2524_left : Option (Grid 12) := box27686_28_gram2524_leftRows.map Grid.ofRows
theorem box27686_28_gram2524_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2523_left 0 0 1 7 (-73213142929832) false = box27686_28_gram2524_left := by decide +kernel

def box27686_28_gram2524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2523_left 0 0 1 7 (-73213142929832) true).map Grid.toRows)
def box27686_28_gram2524_right : Option (Grid 12) := box27686_28_gram2524_rightRows.map Grid.ofRows
theorem box27686_28_gram2524_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2523_left 0 0 1 7 (-73213142929832) true = box27686_28_gram2524_right := by decide +kernel

def box27686_28_gram2525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2524_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
def box27686_28_gram2525_run0 : Option (Grid 12) := box27686_28_gram2525_run0Rows.map Grid.ofRows
theorem box27686_28_gram2525_run0_eq : (box27686_28_gram2524_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_28_gram2525_run0 := by decide +kernel

theorem box27686_28_gram2525_run : box27686_28_gram2524_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_28_gram2525_run0 :=
  box27686_28_gram2525_run0_eq

def box27686_28_gram2525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2525_run0 0 0 3 7 (91526551771896) false).map Grid.toRows)
def box27686_28_gram2525_left : Option (Grid 12) := box27686_28_gram2525_leftRows.map Grid.ofRows
theorem box27686_28_gram2525_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2525_run0 0 0 3 7 (91526551771896) false = box27686_28_gram2525_left := by decide +kernel

def box27686_28_gram2525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2525_run0 0 0 3 7 (91526551771896) true).map Grid.toRows)
def box27686_28_gram2525_right : Option (Grid 12) := box27686_28_gram2525_rightRows.map Grid.ofRows
theorem box27686_28_gram2525_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2525_run0 0 0 3 7 (91526551771896) true = box27686_28_gram2525_right := by decide +kernel

theorem box27686_28_gram2526_run : box27686_28_gram2525_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2525_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2525_left

def box27686_28_gram2526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2525_left 0 0 1 10 (141507325715165) false).map Grid.toRows)
def box27686_28_gram2526_left : Option (Grid 12) := box27686_28_gram2526_leftRows.map Grid.ofRows
theorem box27686_28_gram2526_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2525_left 0 0 1 10 (141507325715165) false = box27686_28_gram2526_left := by decide +kernel

def box27686_28_gram2526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2525_left 0 0 1 10 (141507325715165) true).map Grid.toRows)
def box27686_28_gram2526_right : Option (Grid 12) := box27686_28_gram2526_rightRows.map Grid.ofRows
theorem box27686_28_gram2526_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2525_left 0 0 1 10 (141507325715165) true = box27686_28_gram2526_right := by decide +kernel

theorem box27686_28_gram2574_run : box27686_28_gram2524_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2524_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2524_right

def box27686_28_gram2574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2524_right 0 0 3 7 (91526551771896) false).map Grid.toRows)
def box27686_28_gram2574_left : Option (Grid 12) := box27686_28_gram2574_leftRows.map Grid.ofRows
theorem box27686_28_gram2574_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2524_right 0 0 3 7 (91526551771896) false = box27686_28_gram2574_left := by decide +kernel

def box27686_28_gram2574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2524_right 0 0 3 7 (91526551771896) true).map Grid.toRows)
def box27686_28_gram2574_right : Option (Grid 12) := box27686_28_gram2574_rightRows.map Grid.ofRows
theorem box27686_28_gram2574_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2524_right 0 0 3 7 (91526551771896) true = box27686_28_gram2574_right := by decide +kernel

theorem box27686_28_gram2575_run : box27686_28_gram2574_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2574_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2574_left

def box27686_28_gram2575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2574_left 0 0 1 10 (141507325715165) false).map Grid.toRows)
def box27686_28_gram2575_left : Option (Grid 12) := box27686_28_gram2575_leftRows.map Grid.ofRows
theorem box27686_28_gram2575_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2574_left 0 0 1 10 (141507325715165) false = box27686_28_gram2575_left := by decide +kernel

def box27686_28_gram2575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2574_left 0 0 1 10 (141507325715165) true).map Grid.toRows)
def box27686_28_gram2575_right : Option (Grid 12) := box27686_28_gram2575_rightRows.map Grid.ofRows
theorem box27686_28_gram2575_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2574_left 0 0 1 10 (141507325715165) true = box27686_28_gram2575_right := by decide +kernel

theorem box27686_28_gram2576_run : box27686_28_gram2575_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2575_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2575_left

def box27686_28_gram2576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2575_left 0 0 1 7 (-50995752594271) false).map Grid.toRows)
def box27686_28_gram2576_left : Option (Grid 12) := box27686_28_gram2576_leftRows.map Grid.ofRows
theorem box27686_28_gram2576_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2575_left 0 0 1 7 (-50995752594271) false = box27686_28_gram2576_left := by decide +kernel

def box27686_28_gram2576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2575_left 0 0 1 7 (-50995752594271) true).map Grid.toRows)
def box27686_28_gram2576_right : Option (Grid 12) := box27686_28_gram2576_rightRows.map Grid.ofRows
theorem box27686_28_gram2576_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2575_left 0 0 1 7 (-50995752594271) true = box27686_28_gram2576_right := by decide +kernel

theorem box27686_28_gram2577_run : box27686_28_gram2576_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2576_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2576_left

def box27686_28_gram2577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2576_left 0 0 3 7 (79764736570182) false).map Grid.toRows)
def box27686_28_gram2577_left : Option (Grid 12) := box27686_28_gram2577_leftRows.map Grid.ofRows
theorem box27686_28_gram2577_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2576_left 0 0 3 7 (79764736570182) false = box27686_28_gram2577_left := by decide +kernel

def box27686_28_gram2577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2576_left 0 0 3 7 (79764736570182) true).map Grid.toRows)
def box27686_28_gram2577_right : Option (Grid 12) := box27686_28_gram2577_rightRows.map Grid.ofRows
theorem box27686_28_gram2577_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2576_left 0 0 3 7 (79764736570182) true = box27686_28_gram2577_right := by decide +kernel

theorem box27686_28_gram2578_run : box27686_28_gram2577_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2577_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2577_left

def box27686_28_gram2578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2577_left 0 0 1 10 (130234429369519) false).map Grid.toRows)
def box27686_28_gram2578_left : Option (Grid 12) := box27686_28_gram2578_leftRows.map Grid.ofRows
theorem box27686_28_gram2578_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2577_left 0 0 1 10 (130234429369519) false = box27686_28_gram2578_left := by decide +kernel

def box27686_28_gram2578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2577_left 0 0 1 10 (130234429369519) true).map Grid.toRows)
def box27686_28_gram2578_right : Option (Grid 12) := box27686_28_gram2578_rightRows.map Grid.ofRows
theorem box27686_28_gram2578_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2577_left 0 0 1 10 (130234429369519) true = box27686_28_gram2578_right := by decide +kernel

theorem box27686_28_gram2605_run : box27686_28_gram2577_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2577_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2577_right

def box27686_28_gram2605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2577_right 0 0 1 10 (130234429369519) false).map Grid.toRows)
def box27686_28_gram2605_left : Option (Grid 12) := box27686_28_gram2605_leftRows.map Grid.ofRows
theorem box27686_28_gram2605_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2577_right 0 0 1 10 (130234429369519) false = box27686_28_gram2605_left := by decide +kernel

def box27686_28_gram2605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2577_right 0 0 1 10 (130234429369519) true).map Grid.toRows)
def box27686_28_gram2605_right : Option (Grid 12) := box27686_28_gram2605_rightRows.map Grid.ofRows
theorem box27686_28_gram2605_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2577_right 0 0 1 10 (130234429369519) true = box27686_28_gram2605_right := by decide +kernel

theorem box27686_28_gram2634_run : box27686_28_gram2576_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2576_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2576_right

def box27686_28_gram2634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2576_right 0 0 3 7 (79764736570182) false).map Grid.toRows)
def box27686_28_gram2634_left : Option (Grid 12) := box27686_28_gram2634_leftRows.map Grid.ofRows
theorem box27686_28_gram2634_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2576_right 0 0 3 7 (79764736570182) false = box27686_28_gram2634_left := by decide +kernel

def box27686_28_gram2634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2576_right 0 0 3 7 (79764736570182) true).map Grid.toRows)
def box27686_28_gram2634_right : Option (Grid 12) := box27686_28_gram2634_rightRows.map Grid.ofRows
theorem box27686_28_gram2634_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2576_right 0 0 3 7 (79764736570182) true = box27686_28_gram2634_right := by decide +kernel

def box27686_28_gram2635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2634_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_28_gram2635_run0 : Option (Grid 12) := box27686_28_gram2635_run0Rows.map Grid.ofRows
theorem box27686_28_gram2635_run0_eq : (box27686_28_gram2634_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_28_gram2635_run0 := by decide +kernel

theorem box27686_28_gram2635_run : box27686_28_gram2634_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_28_gram2635_run0 :=
  box27686_28_gram2635_run0_eq

def box27686_28_gram2635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2635_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
def box27686_28_gram2635_left : Option (Grid 12) := box27686_28_gram2635_leftRows.map Grid.ofRows
theorem box27686_28_gram2635_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2635_run0 0 0 1 10 (130234429369519) false = box27686_28_gram2635_left := by decide +kernel

def box27686_28_gram2635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2635_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
def box27686_28_gram2635_right : Option (Grid 12) := box27686_28_gram2635_rightRows.map Grid.ofRows
theorem box27686_28_gram2635_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2635_run0 0 0 1 10 (130234429369519) true = box27686_28_gram2635_right := by decide +kernel

theorem box27686_28_gram2677_run : box27686_28_gram2575_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2575_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2575_right

def box27686_28_gram2677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2575_right 0 0 1 7 (-50995752594271) false).map Grid.toRows)
def box27686_28_gram2677_left : Option (Grid 12) := box27686_28_gram2677_leftRows.map Grid.ofRows
theorem box27686_28_gram2677_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2575_right 0 0 1 7 (-50995752594271) false = box27686_28_gram2677_left := by decide +kernel

def box27686_28_gram2677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2575_right 0 0 1 7 (-50995752594271) true).map Grid.toRows)
def box27686_28_gram2677_right : Option (Grid 12) := box27686_28_gram2677_rightRows.map Grid.ofRows
theorem box27686_28_gram2677_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2575_right 0 0 1 7 (-50995752594271) true = box27686_28_gram2677_right := by decide +kernel

theorem box27686_28_gram2678_run : box27686_28_gram2677_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2677_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2677_left

def box27686_28_gram2678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2677_left 0 0 3 7 (79764736570182) false).map Grid.toRows)
def box27686_28_gram2678_left : Option (Grid 12) := box27686_28_gram2678_leftRows.map Grid.ofRows
theorem box27686_28_gram2678_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2677_left 0 0 3 7 (79764736570182) false = box27686_28_gram2678_left := by decide +kernel

def box27686_28_gram2678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2677_left 0 0 3 7 (79764736570182) true).map Grid.toRows)
def box27686_28_gram2678_right : Option (Grid 12) := box27686_28_gram2678_rightRows.map Grid.ofRows
theorem box27686_28_gram2678_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2677_left 0 0 3 7 (79764736570182) true = box27686_28_gram2678_right := by decide +kernel

def box27686_28_gram2679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2678_left.bind (run row27686Orientation.signs 4 0x92303270a3717031))).map Grid.toRows)
def box27686_28_gram2679_run0 : Option (Grid 12) := box27686_28_gram2679_run0Rows.map Grid.ofRows
theorem box27686_28_gram2679_run0_eq : (box27686_28_gram2678_left.bind (run row27686Orientation.signs 4 0x92303270a3717031)) = box27686_28_gram2679_run0 := by decide +kernel

theorem box27686_28_gram2679_run : box27686_28_gram2678_left.bind (run row27686Orientation.signs 4 0x92303270a3717031) = box27686_28_gram2679_run0 :=
  box27686_28_gram2679_run0_eq

def box27686_28_gram2679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2679_run0 0 0 1 10 (152780222060810) false).map Grid.toRows)
def box27686_28_gram2679_left : Option (Grid 12) := box27686_28_gram2679_leftRows.map Grid.ofRows
theorem box27686_28_gram2679_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2679_run0 0 0 1 10 (152780222060810) false = box27686_28_gram2679_left := by decide +kernel

def box27686_28_gram2679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2679_run0 0 0 1 10 (152780222060810) true).map Grid.toRows)
def box27686_28_gram2679_right : Option (Grid 12) := box27686_28_gram2679_rightRows.map Grid.ofRows
theorem box27686_28_gram2679_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2679_run0 0 0 1 10 (152780222060810) true = box27686_28_gram2679_right := by decide +kernel

theorem box27686_28_gram2732_run : box27686_28_gram2574_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2574_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2574_right

def box27686_28_gram2732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2574_right 0 0 1 10 (141507325715165) false).map Grid.toRows)
def box27686_28_gram2732_left : Option (Grid 12) := box27686_28_gram2732_leftRows.map Grid.ofRows
theorem box27686_28_gram2732_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2574_right 0 0 1 10 (141507325715165) false = box27686_28_gram2732_left := by decide +kernel

def box27686_28_gram2732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2574_right 0 0 1 10 (141507325715165) true).map Grid.toRows)
def box27686_28_gram2732_right : Option (Grid 12) := box27686_28_gram2732_rightRows.map Grid.ofRows
theorem box27686_28_gram2732_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2574_right 0 0 1 10 (141507325715165) true = box27686_28_gram2732_right := by decide +kernel

theorem box27686_28_gram2733_run : box27686_28_gram2732_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2732_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2732_left

def box27686_28_gram2733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2732_left 0 0 1 7 (-50995752594271) false).map Grid.toRows)
def box27686_28_gram2733_left : Option (Grid 12) := box27686_28_gram2733_leftRows.map Grid.ofRows
theorem box27686_28_gram2733_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2732_left 0 0 1 7 (-50995752594271) false = box27686_28_gram2733_left := by decide +kernel

def box27686_28_gram2733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2732_left 0 0 1 7 (-50995752594271) true).map Grid.toRows)
def box27686_28_gram2733_right : Option (Grid 12) := box27686_28_gram2733_rightRows.map Grid.ofRows
theorem box27686_28_gram2733_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2732_left 0 0 1 7 (-50995752594271) true = box27686_28_gram2733_right := by decide +kernel

def box27686_28_gram2734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2733_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_28_gram2734_run0 : Option (Grid 12) := box27686_28_gram2734_run0Rows.map Grid.ofRows
theorem box27686_28_gram2734_run0_eq : (box27686_28_gram2733_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_28_gram2734_run0 := by decide +kernel

theorem box27686_28_gram2734_run : box27686_28_gram2733_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_28_gram2734_run0 :=
  box27686_28_gram2734_run0_eq

def box27686_28_gram2734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2734_run0 0 0 3 7 (103288366973610) false).map Grid.toRows)
def box27686_28_gram2734_left : Option (Grid 12) := box27686_28_gram2734_leftRows.map Grid.ofRows
theorem box27686_28_gram2734_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2734_run0 0 0 3 7 (103288366973610) false = box27686_28_gram2734_left := by decide +kernel

def box27686_28_gram2734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2734_run0 0 0 3 7 (103288366973610) true).map Grid.toRows)
def box27686_28_gram2734_right : Option (Grid 12) := box27686_28_gram2734_rightRows.map Grid.ofRows
theorem box27686_28_gram2734_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2734_run0 0 0 3 7 (103288366973610) true = box27686_28_gram2734_right := by decide +kernel

def box27686_28_gram2822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1030_right.bind (run row27686Orientation.signs 6 0x321092302130321021303271))).map Grid.toRows)
def box27686_28_gram2822_run0 : Option (Grid 12) := box27686_28_gram2822_run0Rows.map Grid.ofRows
theorem box27686_28_gram2822_run0_eq : (box27686_28_gram1030_right.bind (run row27686Orientation.signs 6 0x321092302130321021303271)) = box27686_28_gram2822_run0 := by decide +kernel

theorem box27686_28_gram2822_run : box27686_28_gram1030_right.bind (run row27686Orientation.signs 6 0x321092302130321021303271) = box27686_28_gram2822_run0 :=
  box27686_28_gram2822_run0_eq

def box27686_28_gram2822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2822_run0 0 0 1 10 (118961533023874) false).map Grid.toRows)
def box27686_28_gram2822_left : Option (Grid 12) := box27686_28_gram2822_leftRows.map Grid.ofRows
theorem box27686_28_gram2822_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2822_run0 0 0 1 10 (118961533023874) false = box27686_28_gram2822_left := by decide +kernel

def box27686_28_gram2822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2822_run0 0 0 1 10 (118961533023874) true).map Grid.toRows)
def box27686_28_gram2822_right : Option (Grid 12) := box27686_28_gram2822_rightRows.map Grid.ofRows
theorem box27686_28_gram2822_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2822_run0 0 0 1 10 (118961533023874) true = box27686_28_gram2822_right := by decide +kernel

theorem box27686_28_gram2823_run : box27686_28_gram2822_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2822_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2822_left

def box27686_28_gram2823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2822_left 0 0 3 7 (162097442982182) false).map Grid.toRows)
def box27686_28_gram2823_left : Option (Grid 12) := box27686_28_gram2823_leftRows.map Grid.ofRows
theorem box27686_28_gram2823_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2822_left 0 0 3 7 (162097442982182) false = box27686_28_gram2823_left := by decide +kernel

def box27686_28_gram2823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2822_left 0 0 3 7 (162097442982182) true).map Grid.toRows)
def box27686_28_gram2823_right : Option (Grid 12) := box27686_28_gram2823_rightRows.map Grid.ofRows
theorem box27686_28_gram2823_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2822_left 0 0 3 7 (162097442982182) true = box27686_28_gram2823_right := by decide +kernel

theorem box27686_28_gram2824_run : box27686_28_gram2823_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2823_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2823_left

def box27686_28_gram2824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2823_left 0 0 1 7 (-75233164462893) false).map Grid.toRows)
def box27686_28_gram2824_left : Option (Grid 12) := box27686_28_gram2824_leftRows.map Grid.ofRows
theorem box27686_28_gram2824_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2823_left 0 0 1 7 (-75233164462893) false = box27686_28_gram2824_left := by decide +kernel

def box27686_28_gram2824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2823_left 0 0 1 7 (-75233164462893) true).map Grid.toRows)
def box27686_28_gram2824_right : Option (Grid 12) := box27686_28_gram2824_rightRows.map Grid.ofRows
theorem box27686_28_gram2824_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2823_left 0 0 1 7 (-75233164462893) true = box27686_28_gram2824_right := by decide +kernel

theorem box27686_28_gram2826_run : box27686_28_gram2824_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2824_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2824_right

def box27686_28_gram2826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2824_right 0 0 1 10 (73869947641292) false).map Grid.toRows)
def box27686_28_gram2826_left : Option (Grid 12) := box27686_28_gram2826_leftRows.map Grid.ofRows
theorem box27686_28_gram2826_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2824_right 0 0 1 10 (73869947641292) false = box27686_28_gram2826_left := by decide +kernel

def box27686_28_gram2826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2824_right 0 0 1 10 (73869947641292) true).map Grid.toRows)
def box27686_28_gram2826_right : Option (Grid 12) := box27686_28_gram2826_rightRows.map Grid.ofRows
theorem box27686_28_gram2826_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2824_right 0 0 1 10 (73869947641292) true = box27686_28_gram2826_right := by decide +kernel

def box27686_28_gram2838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2826_right.bind (run row27686Orientation.signs 1 0xa381))).map Grid.toRows)
def box27686_28_gram2838_run0 : Option (Grid 12) := box27686_28_gram2838_run0Rows.map Grid.ofRows
theorem box27686_28_gram2838_run0_eq : (box27686_28_gram2826_right.bind (run row27686Orientation.signs 1 0xa381)) = box27686_28_gram2838_run0 := by decide +kernel

theorem box27686_28_gram2838_run : box27686_28_gram2826_right.bind (run row27686Orientation.signs 1 0xa381) = box27686_28_gram2838_run0 :=
  box27686_28_gram2838_run0_eq

def box27686_28_gram2838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2838_run0 0 0 3 7 (138573812578753) false).map Grid.toRows)
def box27686_28_gram2838_left : Option (Grid 12) := box27686_28_gram2838_leftRows.map Grid.ofRows
theorem box27686_28_gram2838_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2838_run0 0 0 3 7 (138573812578753) false = box27686_28_gram2838_left := by decide +kernel

def box27686_28_gram2838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2838_run0 0 0 3 7 (138573812578753) true).map Grid.toRows)
def box27686_28_gram2838_right : Option (Grid 12) := box27686_28_gram2838_rightRows.map Grid.ofRows
theorem box27686_28_gram2838_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2838_run0 0 0 3 7 (138573812578753) true = box27686_28_gram2838_right := by decide +kernel

def box27686_28_gram2839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2838_left.bind (run row27686Orientation.signs 1 0xa273))).map Grid.toRows)
def box27686_28_gram2839_run0 : Option (Grid 12) := box27686_28_gram2839_run0Rows.map Grid.ofRows
theorem box27686_28_gram2839_run0_eq : (box27686_28_gram2838_left.bind (run row27686Orientation.signs 1 0xa273)) = box27686_28_gram2839_run0 := by decide +kernel

theorem box27686_28_gram2839_run : box27686_28_gram2838_left.bind (run row27686Orientation.signs 1 0xa273) = box27686_28_gram2839_run0 :=
  box27686_28_gram2839_run0_eq

def box27686_28_gram2839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2839_run0 0 0 1 7 (-52005763360802) false).map Grid.toRows)
def box27686_28_gram2839_left : Option (Grid 12) := box27686_28_gram2839_leftRows.map Grid.ofRows
theorem box27686_28_gram2839_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2839_run0 0 0 1 7 (-52005763360802) false = box27686_28_gram2839_left := by decide +kernel

def box27686_28_gram2839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2839_run0 0 0 1 7 (-52005763360802) true).map Grid.toRows)
def box27686_28_gram2839_right : Option (Grid 12) := box27686_28_gram2839_rightRows.map Grid.ofRows
theorem box27686_28_gram2839_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2839_run0 0 0 1 7 (-52005763360802) true = box27686_28_gram2839_right := by decide +kernel

theorem box27686_28_gram2845_run : box27686_28_gram2839_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2839_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2839_right

def box27686_28_gram2845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2839_right 0 0 1 10 (96415740332583) false).map Grid.toRows)
def box27686_28_gram2845_left : Option (Grid 12) := box27686_28_gram2845_leftRows.map Grid.ofRows
theorem box27686_28_gram2845_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2839_right 0 0 1 10 (96415740332583) false = box27686_28_gram2845_left := by decide +kernel

def box27686_28_gram2845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2839_right 0 0 1 10 (96415740332583) true).map Grid.toRows)
def box27686_28_gram2845_right : Option (Grid 12) := box27686_28_gram2845_rightRows.map Grid.ofRows
theorem box27686_28_gram2845_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2839_right 0 0 1 10 (96415740332583) true = box27686_28_gram2845_right := by decide +kernel

def box27686_28_gram2846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2845_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
def box27686_28_gram2846_run0 : Option (Grid 12) := box27686_28_gram2846_run0Rows.map Grid.ofRows
theorem box27686_28_gram2846_run0_eq : (box27686_28_gram2845_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_28_gram2846_run0 := by decide +kernel

theorem box27686_28_gram2846_run : box27686_28_gram2845_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_28_gram2846_run0 :=
  box27686_28_gram2846_run0_eq

def box27686_28_gram2846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2846_run0 0 0 3 7 (126811997377039) false).map Grid.toRows)
def box27686_28_gram2846_left : Option (Grid 12) := box27686_28_gram2846_leftRows.map Grid.ofRows
theorem box27686_28_gram2846_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2846_run0 0 0 3 7 (126811997377039) false = box27686_28_gram2846_left := by decide +kernel

def box27686_28_gram2846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2846_run0 0 0 3 7 (126811997377039) true).map Grid.toRows)
def box27686_28_gram2846_right : Option (Grid 12) := box27686_28_gram2846_rightRows.map Grid.ofRows
theorem box27686_28_gram2846_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2846_run0 0 0 3 7 (126811997377039) true = box27686_28_gram2846_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
