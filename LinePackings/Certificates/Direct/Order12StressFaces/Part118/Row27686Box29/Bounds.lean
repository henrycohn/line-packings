module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_29_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (209144703789039, 209329421742506)))).map Grid.toRows)
def box27686_29_start : Option (Grid 12) := box27686_29_startRows.map Grid.ofRows
theorem box27686_29_start_eq : (some (angleStart row27686Pattern row27686Cuts (209144703789039, 209329421742506))) = box27686_29_start := by decide +kernel

def box27686_29_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_start.bind (run row27686Orientation.signs 2 0x43909140))).map Grid.toRows)
def box27686_29_gram0_run0 : Option (Grid 12) := box27686_29_gram0_run0Rows.map Grid.ofRows
theorem box27686_29_gram0_run0_eq : (box27686_29_start.bind (run row27686Orientation.signs 2 0x43909140)) = box27686_29_gram0_run0 := by decide +kernel

theorem box27686_29_gram0_run : box27686_29_start.bind (run row27686Orientation.signs 2 0x43909140) = box27686_29_gram0_run0 :=
  box27686_29_gram0_run0_eq

def box27686_29_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram0_run0 0 0 3 7 (21381568041010) false).map Grid.toRows)
def box27686_29_gram0_left : Option (Grid 12) := box27686_29_gram0_leftRows.map Grid.ofRows
theorem box27686_29_gram0_left_eq : splitChild? row27686Orientation.signs box27686_29_gram0_run0 0 0 3 7 (21381568041010) false = box27686_29_gram0_left := by decide +kernel

def box27686_29_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram0_run0 0 0 3 7 (21381568041010) true).map Grid.toRows)
def box27686_29_gram0_right : Option (Grid 12) := box27686_29_gram0_rightRows.map Grid.ofRows
theorem box27686_29_gram0_right_eq : splitChild? row27686Orientation.signs box27686_29_gram0_run0 0 0 3 7 (21381568041010) true = box27686_29_gram0_right := by decide +kernel

theorem box27686_29_gram1_run : box27686_29_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram0_left

def box27686_29_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram0_left 0 0 3 7 (-72592358809738) false).map Grid.toRows)
def box27686_29_gram1_left : Option (Grid 12) := box27686_29_gram1_leftRows.map Grid.ofRows
theorem box27686_29_gram1_left_eq : splitChild? row27686Orientation.signs box27686_29_gram0_left 0 0 3 7 (-72592358809738) false = box27686_29_gram1_left := by decide +kernel

def box27686_29_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram0_left 0 0 3 7 (-72592358809738) true).map Grid.toRows)
def box27686_29_gram1_right : Option (Grid 12) := box27686_29_gram1_rightRows.map Grid.ofRows
theorem box27686_29_gram1_right_eq : splitChild? row27686Orientation.signs box27686_29_gram0_left 0 0 3 7 (-72592358809738) true = box27686_29_gram1_right := by decide +kernel

theorem box27686_29_gram33_run : box27686_29_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1_right

def box27686_29_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1_right 0 0 1 7 (-119328273203173) false).map Grid.toRows)
def box27686_29_gram33_left : Option (Grid 12) := box27686_29_gram33_leftRows.map Grid.ofRows
theorem box27686_29_gram33_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1_right 0 0 1 7 (-119328273203173) false = box27686_29_gram33_left := by decide +kernel

def box27686_29_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1_right 0 0 1 7 (-119328273203173) true).map Grid.toRows)
def box27686_29_gram33_right : Option (Grid 12) := box27686_29_gram33_rightRows.map Grid.ofRows
theorem box27686_29_gram33_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1_right 0 0 1 7 (-119328273203173) true = box27686_29_gram33_right := by decide +kernel

theorem box27686_29_gram34_run : box27686_29_gram33_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram33_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram33_left

def box27686_29_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram33_left 0 0 1 10 (119328273203173) false).map Grid.toRows)
def box27686_29_gram34_left : Option (Grid 12) := box27686_29_gram34_leftRows.map Grid.ofRows
theorem box27686_29_gram34_left_eq : splitChild? row27686Orientation.signs box27686_29_gram33_left 0 0 1 10 (119328273203173) false = box27686_29_gram34_left := by decide +kernel

def box27686_29_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram33_left 0 0 1 10 (119328273203173) true).map Grid.toRows)
def box27686_29_gram34_right : Option (Grid 12) := box27686_29_gram34_rightRows.map Grid.ofRows
theorem box27686_29_gram34_right_eq : splitChild? row27686Orientation.signs box27686_29_gram33_left 0 0 1 10 (119328273203173) true = box27686_29_gram34_right := by decide +kernel

theorem box27686_29_gram35_run : box27686_29_gram34_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram34_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram34_left

def box27686_29_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram34_left 0 0 3 7 (-25605395384364) false).map Grid.toRows)
def box27686_29_gram35_left : Option (Grid 12) := box27686_29_gram35_leftRows.map Grid.ofRows
theorem box27686_29_gram35_left_eq : splitChild? row27686Orientation.signs box27686_29_gram34_left 0 0 3 7 (-25605395384364) false = box27686_29_gram35_left := by decide +kernel

def box27686_29_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram34_left 0 0 3 7 (-25605395384364) true).map Grid.toRows)
def box27686_29_gram35_right : Option (Grid 12) := box27686_29_gram35_rightRows.map Grid.ofRows
theorem box27686_29_gram35_right_eq : splitChild? row27686Orientation.signs box27686_29_gram34_left 0 0 3 7 (-25605395384364) true = box27686_29_gram35_right := by decide +kernel

theorem box27686_29_gram122_run : box27686_29_gram34_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram34_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram34_right

def box27686_29_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram34_right 0 0 3 7 (-25605395384364) false).map Grid.toRows)
def box27686_29_gram122_left : Option (Grid 12) := box27686_29_gram122_leftRows.map Grid.ofRows
theorem box27686_29_gram122_left_eq : splitChild? row27686Orientation.signs box27686_29_gram34_right 0 0 3 7 (-25605395384364) false = box27686_29_gram122_left := by decide +kernel

def box27686_29_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram34_right 0 0 3 7 (-25605395384364) true).map Grid.toRows)
def box27686_29_gram122_right : Option (Grid 12) := box27686_29_gram122_rightRows.map Grid.ofRows
theorem box27686_29_gram122_right_eq : splitChild? row27686Orientation.signs box27686_29_gram34_right 0 0 3 7 (-25605395384364) true = box27686_29_gram122_right := by decide +kernel

def box27686_29_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram122_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
def box27686_29_gram123_run0 : Option (Grid 12) := box27686_29_gram123_run0Rows.map Grid.ofRows
theorem box27686_29_gram123_run0_eq : (box27686_29_gram122_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_29_gram123_run0 := by decide +kernel

theorem box27686_29_gram123_run : box27686_29_gram122_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_29_gram123_run0 :=
  box27686_29_gram123_run0_eq

def box27686_29_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram123_run0 0 0 1 7 (-164328847472840) false).map Grid.toRows)
def box27686_29_gram123_left : Option (Grid 12) := box27686_29_gram123_leftRows.map Grid.ofRows
theorem box27686_29_gram123_left_eq : splitChild? row27686Orientation.signs box27686_29_gram123_run0 0 0 1 7 (-164328847472840) false = box27686_29_gram123_left := by decide +kernel

def box27686_29_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram123_run0 0 0 1 7 (-164328847472840) true).map Grid.toRows)
def box27686_29_gram123_right : Option (Grid 12) := box27686_29_gram123_rightRows.map Grid.ofRows
theorem box27686_29_gram123_right_eq : splitChild? row27686Orientation.signs box27686_29_gram123_run0 0 0 1 7 (-164328847472840) true = box27686_29_gram123_right := by decide +kernel

def box27686_29_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram122_right.bind (run row27686Orientation.signs 1 0x2173))).map Grid.toRows)
def box27686_29_gram168_run0 : Option (Grid 12) := box27686_29_gram168_run0Rows.map Grid.ofRows
theorem box27686_29_gram168_run0_eq : (box27686_29_gram122_right.bind (run row27686Orientation.signs 1 0x2173)) = box27686_29_gram168_run0 := by decide +kernel

theorem box27686_29_gram168_run : box27686_29_gram122_right.bind (run row27686Orientation.signs 1 0x2173) = box27686_29_gram168_run0 :=
  box27686_29_gram168_run0_eq

def box27686_29_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram168_run0 0 0 1 10 (164328847472839) false).map Grid.toRows)
def box27686_29_gram168_left : Option (Grid 12) := box27686_29_gram168_leftRows.map Grid.ofRows
theorem box27686_29_gram168_left_eq : splitChild? row27686Orientation.signs box27686_29_gram168_run0 0 0 1 10 (164328847472839) false = box27686_29_gram168_left := by decide +kernel

def box27686_29_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram168_run0 0 0 1 10 (164328847472839) true).map Grid.toRows)
def box27686_29_gram168_right : Option (Grid 12) := box27686_29_gram168_rightRows.map Grid.ofRows
theorem box27686_29_gram168_right_eq : splitChild? row27686Orientation.signs box27686_29_gram168_run0 0 0 1 10 (164328847472839) true = box27686_29_gram168_right := by decide +kernel

def box27686_29_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram168_left.bind (run row27686Orientation.signs 1 0x3210))).map Grid.toRows)
def box27686_29_gram169_run0 : Option (Grid 12) := box27686_29_gram169_run0Rows.map Grid.ofRows
theorem box27686_29_gram169_run0_eq : (box27686_29_gram168_left.bind (run row27686Orientation.signs 1 0x3210)) = box27686_29_gram169_run0 := by decide +kernel

theorem box27686_29_gram169_run : box27686_29_gram168_left.bind (run row27686Orientation.signs 1 0x3210) = box27686_29_gram169_run0 :=
  box27686_29_gram169_run0_eq

def box27686_29_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram169_run0 0 0 1 7 (-159708076130417) false).map Grid.toRows)
def box27686_29_gram169_left : Option (Grid 12) := box27686_29_gram169_leftRows.map Grid.ofRows
theorem box27686_29_gram169_left_eq : splitChild? row27686Orientation.signs box27686_29_gram169_run0 0 0 1 7 (-159708076130417) false = box27686_29_gram169_left := by decide +kernel

def box27686_29_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram169_run0 0 0 1 7 (-159708076130417) true).map Grid.toRows)
def box27686_29_gram169_right : Option (Grid 12) := box27686_29_gram169_rightRows.map Grid.ofRows
theorem box27686_29_gram169_right_eq : splitChild? row27686Orientation.signs box27686_29_gram169_run0 0 0 1 7 (-159708076130417) true = box27686_29_gram169_right := by decide +kernel

def box27686_29_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram169_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_29_gram171_run0 : Option (Grid 12) := box27686_29_gram171_run0Rows.map Grid.ofRows
theorem box27686_29_gram171_run0_eq : (box27686_29_gram169_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_29_gram171_run0 := by decide +kernel

theorem box27686_29_gram171_run : box27686_29_gram169_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_29_gram171_run0 :=
  box27686_29_gram171_run0_eq

def box27686_29_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram171_run0 0 0 3 7 (-2111913671677) false).map Grid.toRows)
def box27686_29_gram171_left : Option (Grid 12) := box27686_29_gram171_leftRows.map Grid.ofRows
theorem box27686_29_gram171_left_eq : splitChild? row27686Orientation.signs box27686_29_gram171_run0 0 0 3 7 (-2111913671677) false = box27686_29_gram171_left := by decide +kernel

def box27686_29_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram171_run0 0 0 3 7 (-2111913671677) true).map Grid.toRows)
def box27686_29_gram171_right : Option (Grid 12) := box27686_29_gram171_rightRows.map Grid.ofRows
theorem box27686_29_gram171_right_eq : splitChild? row27686Orientation.signs box27686_29_gram171_run0 0 0 3 7 (-2111913671677) true = box27686_29_gram171_right := by decide +kernel

theorem box27686_29_gram172_run : box27686_29_gram171_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram171_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram171_left

def box27686_29_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram171_left 0 0 1 10 (141828560338006) false).map Grid.toRows)
def box27686_29_gram172_left : Option (Grid 12) := box27686_29_gram172_leftRows.map Grid.ofRows
theorem box27686_29_gram172_left_eq : splitChild? row27686Orientation.signs box27686_29_gram171_left 0 0 1 10 (141828560338006) false = box27686_29_gram172_left := by decide +kernel

def box27686_29_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram171_left 0 0 1 10 (141828560338006) true).map Grid.toRows)
def box27686_29_gram172_right : Option (Grid 12) := box27686_29_gram172_rightRows.map Grid.ofRows
theorem box27686_29_gram172_right_eq : splitChild? row27686Orientation.signs box27686_29_gram171_left 0 0 1 10 (141828560338006) true = box27686_29_gram172_right := by decide +kernel

def box27686_29_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram171_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
def box27686_29_gram233_run0 : Option (Grid 12) := box27686_29_gram233_run0Rows.map Grid.ofRows
theorem box27686_29_gram233_run0_eq : (box27686_29_gram171_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_29_gram233_run0 := by decide +kernel

theorem box27686_29_gram233_run : box27686_29_gram171_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_29_gram233_run0 :=
  box27686_29_gram233_run0_eq

def box27686_29_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram233_run0 0 0 1 10 (141828560338006) false).map Grid.toRows)
def box27686_29_gram233_left : Option (Grid 12) := box27686_29_gram233_leftRows.map Grid.ofRows
theorem box27686_29_gram233_left_eq : splitChild? row27686Orientation.signs box27686_29_gram233_run0 0 0 1 10 (141828560338006) false = box27686_29_gram233_left := by decide +kernel

def box27686_29_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram233_run0 0 0 1 10 (141828560338006) true).map Grid.toRows)
def box27686_29_gram233_right : Option (Grid 12) := box27686_29_gram233_rightRows.map Grid.ofRows
theorem box27686_29_gram233_right_eq : splitChild? row27686Orientation.signs box27686_29_gram233_run0 0 0 1 10 (141828560338006) true = box27686_29_gram233_right := by decide +kernel

theorem box27686_29_gram289_run : box27686_29_gram33_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram33_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram33_right

def box27686_29_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram33_right 0 0 1 10 (119328273203173) false).map Grid.toRows)
def box27686_29_gram289_left : Option (Grid 12) := box27686_29_gram289_leftRows.map Grid.ofRows
theorem box27686_29_gram289_left_eq : splitChild? row27686Orientation.signs box27686_29_gram33_right 0 0 1 10 (119328273203173) false = box27686_29_gram289_left := by decide +kernel

def box27686_29_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram33_right 0 0 1 10 (119328273203173) true).map Grid.toRows)
def box27686_29_gram289_right : Option (Grid 12) := box27686_29_gram289_rightRows.map Grid.ofRows
theorem box27686_29_gram289_right_eq : splitChild? row27686Orientation.signs box27686_29_gram33_right 0 0 1 10 (119328273203173) true = box27686_29_gram289_right := by decide +kernel

theorem box27686_29_gram290_run : box27686_29_gram289_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram289_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram289_left

def box27686_29_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram289_left 0 0 3 7 (-25605395384364) false).map Grid.toRows)
def box27686_29_gram290_left : Option (Grid 12) := box27686_29_gram290_leftRows.map Grid.ofRows
theorem box27686_29_gram290_left_eq : splitChild? row27686Orientation.signs box27686_29_gram289_left 0 0 3 7 (-25605395384364) false = box27686_29_gram290_left := by decide +kernel

def box27686_29_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram289_left 0 0 3 7 (-25605395384364) true).map Grid.toRows)
def box27686_29_gram290_right : Option (Grid 12) := box27686_29_gram290_rightRows.map Grid.ofRows
theorem box27686_29_gram290_right_eq : splitChild? row27686Orientation.signs box27686_29_gram289_left 0 0 3 7 (-25605395384364) true = box27686_29_gram290_right := by decide +kernel

theorem box27686_29_gram291_run : box27686_29_gram290_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram290_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram290_left

def box27686_29_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram290_left 0 0 1 7 (-74327698933507) false).map Grid.toRows)
def box27686_29_gram291_left : Option (Grid 12) := box27686_29_gram291_leftRows.map Grid.ofRows
theorem box27686_29_gram291_left_eq : splitChild? row27686Orientation.signs box27686_29_gram290_left 0 0 1 7 (-74327698933507) false = box27686_29_gram291_left := by decide +kernel

def box27686_29_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram290_left 0 0 1 7 (-74327698933507) true).map Grid.toRows)
def box27686_29_gram291_right : Option (Grid 12) := box27686_29_gram291_rightRows.map Grid.ofRows
theorem box27686_29_gram291_right_eq : splitChild? row27686Orientation.signs box27686_29_gram290_left 0 0 1 7 (-74327698933507) true = box27686_29_gram291_right := by decide +kernel

theorem box27686_29_gram292_run : box27686_29_gram291_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram291_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram291_left

def box27686_29_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram291_left 0 0 1 10 (74327698933506) false).map Grid.toRows)
def box27686_29_gram292_left : Option (Grid 12) := box27686_29_gram292_leftRows.map Grid.ofRows
theorem box27686_29_gram292_left_eq : splitChild? row27686Orientation.signs box27686_29_gram291_left 0 0 1 10 (74327698933506) false = box27686_29_gram292_left := by decide +kernel

def box27686_29_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram291_left 0 0 1 10 (74327698933506) true).map Grid.toRows)
def box27686_29_gram292_right : Option (Grid 12) := box27686_29_gram292_rightRows.map Grid.ofRows
theorem box27686_29_gram292_right_eq : splitChild? row27686Orientation.signs box27686_29_gram291_left 0 0 1 10 (74327698933506) true = box27686_29_gram292_right := by decide +kernel

def box27686_29_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram291_right.bind (run row27686Orientation.signs 4 0x7032327087317031))).map Grid.toRows)
def box27686_29_gram339_run0 : Option (Grid 12) := box27686_29_gram339_run0Rows.map Grid.ofRows
theorem box27686_29_gram339_run0_eq : (box27686_29_gram291_right.bind (run row27686Orientation.signs 4 0x7032327087317031)) = box27686_29_gram339_run0 := by decide +kernel

theorem box27686_29_gram339_run : box27686_29_gram291_right.bind (run row27686Orientation.signs 4 0x7032327087317031) = box27686_29_gram339_run0 :=
  box27686_29_gram339_run0_eq

def box27686_29_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram339_run0 0 0 1 10 (74327698933506) false).map Grid.toRows)
def box27686_29_gram339_left : Option (Grid 12) := box27686_29_gram339_leftRows.map Grid.ofRows
theorem box27686_29_gram339_left_eq : splitChild? row27686Orientation.signs box27686_29_gram339_run0 0 0 1 10 (74327698933506) false = box27686_29_gram339_left := by decide +kernel

def box27686_29_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram339_run0 0 0 1 10 (74327698933506) true).map Grid.toRows)
def box27686_29_gram339_right : Option (Grid 12) := box27686_29_gram339_rightRows.map Grid.ofRows
theorem box27686_29_gram339_right_eq : splitChild? row27686Orientation.signs box27686_29_gram339_run0 0 0 1 10 (74327698933506) true = box27686_29_gram339_right := by decide +kernel

theorem box27686_29_gram368_run : box27686_29_gram290_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram290_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram290_right

def box27686_29_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram290_right 0 0 1 7 (-74327698933507) false).map Grid.toRows)
def box27686_29_gram368_left : Option (Grid 12) := box27686_29_gram368_leftRows.map Grid.ofRows
theorem box27686_29_gram368_left_eq : splitChild? row27686Orientation.signs box27686_29_gram290_right 0 0 1 7 (-74327698933507) false = box27686_29_gram368_left := by decide +kernel

def box27686_29_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram290_right 0 0 1 7 (-74327698933507) true).map Grid.toRows)
def box27686_29_gram368_right : Option (Grid 12) := box27686_29_gram368_rightRows.map Grid.ofRows
theorem box27686_29_gram368_right_eq : splitChild? row27686Orientation.signs box27686_29_gram290_right 0 0 1 7 (-74327698933507) true = box27686_29_gram368_right := by decide +kernel

theorem box27686_29_gram369_run : box27686_29_gram368_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram368_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram368_left

def box27686_29_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram368_left 0 0 1 10 (74327698933506) false).map Grid.toRows)
def box27686_29_gram369_left : Option (Grid 12) := box27686_29_gram369_leftRows.map Grid.ofRows
theorem box27686_29_gram369_left_eq : splitChild? row27686Orientation.signs box27686_29_gram368_left 0 0 1 10 (74327698933506) false = box27686_29_gram369_left := by decide +kernel

def box27686_29_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram368_left 0 0 1 10 (74327698933506) true).map Grid.toRows)
def box27686_29_gram369_right : Option (Grid 12) := box27686_29_gram369_rightRows.map Grid.ofRows
theorem box27686_29_gram369_right_eq : splitChild? row27686Orientation.signs box27686_29_gram368_left 0 0 1 10 (74327698933506) true = box27686_29_gram369_right := by decide +kernel

theorem box27686_29_gram391_run : box27686_29_gram369_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram369_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram369_right

def box27686_29_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram369_right 0 0 3 7 (-2111913671677) false).map Grid.toRows)
def box27686_29_gram391_left : Option (Grid 12) := box27686_29_gram391_leftRows.map Grid.ofRows
theorem box27686_29_gram391_left_eq : splitChild? row27686Orientation.signs box27686_29_gram369_right 0 0 3 7 (-2111913671677) false = box27686_29_gram391_left := by decide +kernel

def box27686_29_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram369_right 0 0 3 7 (-2111913671677) true).map Grid.toRows)
def box27686_29_gram391_right : Option (Grid 12) := box27686_29_gram391_rightRows.map Grid.ofRows
theorem box27686_29_gram391_right_eq : splitChild? row27686Orientation.signs box27686_29_gram369_right 0 0 3 7 (-2111913671677) true = box27686_29_gram391_right := by decide +kernel

theorem box27686_29_gram392_run : box27686_29_gram391_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram391_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram391_left

def box27686_29_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram391_left 0 0 1 10 (96827986068339) false).map Grid.toRows)
def box27686_29_gram392_left : Option (Grid 12) := box27686_29_gram392_leftRows.map Grid.ofRows
theorem box27686_29_gram392_left_eq : splitChild? row27686Orientation.signs box27686_29_gram391_left 0 0 1 10 (96827986068339) false = box27686_29_gram392_left := by decide +kernel

def box27686_29_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram391_left 0 0 1 10 (96827986068339) true).map Grid.toRows)
def box27686_29_gram392_right : Option (Grid 12) := box27686_29_gram392_rightRows.map Grid.ofRows
theorem box27686_29_gram392_right_eq : splitChild? row27686Orientation.signs box27686_29_gram391_left 0 0 1 10 (96827986068339) true = box27686_29_gram392_right := by decide +kernel

def box27686_29_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram392_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
def box27686_29_gram402_run0 : Option (Grid 12) := box27686_29_gram402_run0Rows.map Grid.ofRows
theorem box27686_29_gram402_run0_eq : (box27686_29_gram392_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_29_gram402_run0 := by decide +kernel

theorem box27686_29_gram402_run : box27686_29_gram392_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_29_gram402_run0 :=
  box27686_29_gram402_run0_eq

def box27686_29_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram402_run0 0 0 1 7 (-96827986068340) false).map Grid.toRows)
def box27686_29_gram402_left : Option (Grid 12) := box27686_29_gram402_leftRows.map Grid.ofRows
theorem box27686_29_gram402_left_eq : splitChild? row27686Orientation.signs box27686_29_gram402_run0 0 0 1 7 (-96827986068340) false = box27686_29_gram402_left := by decide +kernel

def box27686_29_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram402_run0 0 0 1 7 (-96827986068340) true).map Grid.toRows)
def box27686_29_gram402_right : Option (Grid 12) := box27686_29_gram402_rightRows.map Grid.ofRows
theorem box27686_29_gram402_right_eq : splitChild? row27686Orientation.signs box27686_29_gram402_run0 0 0 1 7 (-96827986068340) true = box27686_29_gram402_right := by decide +kernel

def box27686_29_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram402_right.bind (run row27686Orientation.signs 8 0x92304371a94195413270437554a1a471))).map Grid.toRows)
def box27686_29_gram414_run0 : Option (Grid 12) := box27686_29_gram414_run0Rows.map Grid.ofRows
theorem box27686_29_gram414_run0_eq : (box27686_29_gram402_right.bind (run row27686Orientation.signs 8 0x92304371a94195413270437554a1a471)) = box27686_29_gram414_run0 := by decide +kernel

theorem box27686_29_gram414_run : box27686_29_gram402_right.bind (run row27686Orientation.signs 8 0x92304371a94195413270437554a1a471) = box27686_29_gram414_run0 :=
  box27686_29_gram414_run0_eq

def box27686_29_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram414_run0 0 0 3 7 (-13858654528021) false).map Grid.toRows)
def box27686_29_gram414_left : Option (Grid 12) := box27686_29_gram414_leftRows.map Grid.ofRows
theorem box27686_29_gram414_left_eq : splitChild? row27686Orientation.signs box27686_29_gram414_run0 0 0 3 7 (-13858654528021) false = box27686_29_gram414_left := by decide +kernel

def box27686_29_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram414_run0 0 0 3 7 (-13858654528021) true).map Grid.toRows)
def box27686_29_gram414_right : Option (Grid 12) := box27686_29_gram414_rightRows.map Grid.ofRows
theorem box27686_29_gram414_right_eq : splitChild? row27686Orientation.signs box27686_29_gram414_run0 0 0 3 7 (-13858654528021) true = box27686_29_gram414_right := by decide +kernel

theorem box27686_29_gram435_run : box27686_29_gram391_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram391_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram391_right

def box27686_29_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram391_right 0 0 1 10 (96827986068339) false).map Grid.toRows)
def box27686_29_gram435_left : Option (Grid 12) := box27686_29_gram435_leftRows.map Grid.ofRows
theorem box27686_29_gram435_left_eq : splitChild? row27686Orientation.signs box27686_29_gram391_right 0 0 1 10 (96827986068339) false = box27686_29_gram435_left := by decide +kernel

def box27686_29_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram391_right 0 0 1 10 (96827986068339) true).map Grid.toRows)
def box27686_29_gram435_right : Option (Grid 12) := box27686_29_gram435_rightRows.map Grid.ofRows
theorem box27686_29_gram435_right_eq : splitChild? row27686Orientation.signs box27686_29_gram391_right 0 0 1 10 (96827986068339) true = box27686_29_gram435_right := by decide +kernel

def box27686_29_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram368_right.bind (run row27686Orientation.signs 2 0x70327031))).map Grid.toRows)
def box27686_29_gram468_run0 : Option (Grid 12) := box27686_29_gram468_run0Rows.map Grid.ofRows
theorem box27686_29_gram468_run0_eq : (box27686_29_gram368_right.bind (run row27686Orientation.signs 2 0x70327031)) = box27686_29_gram468_run0 := by decide +kernel

theorem box27686_29_gram468_run : box27686_29_gram368_right.bind (run row27686Orientation.signs 2 0x70327031) = box27686_29_gram468_run0 :=
  box27686_29_gram468_run0_eq

def box27686_29_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram468_run0 0 0 1 10 (74327698933506) false).map Grid.toRows)
def box27686_29_gram468_left : Option (Grid 12) := box27686_29_gram468_leftRows.map Grid.ofRows
theorem box27686_29_gram468_left_eq : splitChild? row27686Orientation.signs box27686_29_gram468_run0 0 0 1 10 (74327698933506) false = box27686_29_gram468_left := by decide +kernel

def box27686_29_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram468_run0 0 0 1 10 (74327698933506) true).map Grid.toRows)
def box27686_29_gram468_right : Option (Grid 12) := box27686_29_gram468_rightRows.map Grid.ofRows
theorem box27686_29_gram468_right_eq : splitChild? row27686Orientation.signs box27686_29_gram468_run0 0 0 1 10 (74327698933506) true = box27686_29_gram468_right := by decide +kernel

theorem box27686_29_gram469_run : box27686_29_gram468_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram468_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram468_left

def box27686_29_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram468_left 0 0 3 7 (-2111913671677) false).map Grid.toRows)
def box27686_29_gram469_left : Option (Grid 12) := box27686_29_gram469_leftRows.map Grid.ofRows
theorem box27686_29_gram469_left_eq : splitChild? row27686Orientation.signs box27686_29_gram468_left 0 0 3 7 (-2111913671677) false = box27686_29_gram469_left := by decide +kernel

def box27686_29_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram468_left 0 0 3 7 (-2111913671677) true).map Grid.toRows)
def box27686_29_gram469_right : Option (Grid 12) := box27686_29_gram469_rightRows.map Grid.ofRows
theorem box27686_29_gram469_right_eq : splitChild? row27686Orientation.signs box27686_29_gram468_left 0 0 3 7 (-2111913671677) true = box27686_29_gram469_right := by decide +kernel

def box27686_29_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram469_right.bind (run row27686Orientation.signs 1 0x3270))).map Grid.toRows)
def box27686_29_gram485_run0 : Option (Grid 12) := box27686_29_gram485_run0Rows.map Grid.ofRows
theorem box27686_29_gram485_run0_eq : (box27686_29_gram469_right.bind (run row27686Orientation.signs 1 0x3270)) = box27686_29_gram485_run0 := by decide +kernel

theorem box27686_29_gram485_run : box27686_29_gram469_right.bind (run row27686Orientation.signs 1 0x3270) = box27686_29_gram485_run0 :=
  box27686_29_gram485_run0_eq

def box27686_29_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram485_run0 0 0 1 7 (-51827411798674) false).map Grid.toRows)
def box27686_29_gram485_left : Option (Grid 12) := box27686_29_gram485_leftRows.map Grid.ofRows
theorem box27686_29_gram485_left_eq : splitChild? row27686Orientation.signs box27686_29_gram485_run0 0 0 1 7 (-51827411798674) false = box27686_29_gram485_left := by decide +kernel

def box27686_29_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram485_run0 0 0 1 7 (-51827411798674) true).map Grid.toRows)
def box27686_29_gram485_right : Option (Grid 12) := box27686_29_gram485_rightRows.map Grid.ofRows
theorem box27686_29_gram485_right_eq : splitChild? row27686Orientation.signs box27686_29_gram485_run0 0 0 1 7 (-51827411798674) true = box27686_29_gram485_right := by decide +kernel

theorem box27686_29_gram502_run : box27686_29_gram468_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram468_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram468_right

def box27686_29_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram468_right 0 0 3 7 (-2111913671677) false).map Grid.toRows)
def box27686_29_gram502_left : Option (Grid 12) := box27686_29_gram502_leftRows.map Grid.ofRows
theorem box27686_29_gram502_left_eq : splitChild? row27686Orientation.signs box27686_29_gram468_right 0 0 3 7 (-2111913671677) false = box27686_29_gram502_left := by decide +kernel

def box27686_29_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram468_right 0 0 3 7 (-2111913671677) true).map Grid.toRows)
def box27686_29_gram502_right : Option (Grid 12) := box27686_29_gram502_rightRows.map Grid.ofRows
theorem box27686_29_gram502_right_eq : splitChild? row27686Orientation.signs box27686_29_gram468_right 0 0 3 7 (-2111913671677) true = box27686_29_gram502_right := by decide +kernel

def box27686_29_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram502_left.bind (run row27686Orientation.signs 8 0x21733210213087a375a32173a3713270))).map Grid.toRows)
def box27686_29_gram503_run0 : Option (Grid 12) := box27686_29_gram503_run0Rows.map Grid.ofRows
theorem box27686_29_gram503_run0_eq : (box27686_29_gram502_left.bind (run row27686Orientation.signs 8 0x21733210213087a375a32173a3713270)) = box27686_29_gram503_run0 := by decide +kernel

theorem box27686_29_gram503_run : box27686_29_gram502_left.bind (run row27686Orientation.signs 8 0x21733210213087a375a32173a3713270) = box27686_29_gram503_run0 :=
  box27686_29_gram503_run0_eq

def box27686_29_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram503_run0 0 0 1 10 (96827986068339) false).map Grid.toRows)
def box27686_29_gram503_left : Option (Grid 12) := box27686_29_gram503_leftRows.map Grid.ofRows
theorem box27686_29_gram503_left_eq : splitChild? row27686Orientation.signs box27686_29_gram503_run0 0 0 1 10 (96827986068339) false = box27686_29_gram503_left := by decide +kernel

def box27686_29_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram503_run0 0 0 1 10 (96827986068339) true).map Grid.toRows)
def box27686_29_gram503_right : Option (Grid 12) := box27686_29_gram503_rightRows.map Grid.ofRows
theorem box27686_29_gram503_right_eq : splitChild? row27686Orientation.signs box27686_29_gram503_run0 0 0 1 10 (96827986068339) true = box27686_29_gram503_right := by decide +kernel

def box27686_29_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram503_right.bind (run row27686Orientation.signs 26 0x9230213032102173213032102173213032102173213032102173713275a121303210217321303210217321303210217321303210))).map Grid.toRows)
def box27686_29_gram515_run0 : Option (Grid 12) := box27686_29_gram515_run0Rows.map Grid.ofRows
theorem box27686_29_gram515_run0_eq : (box27686_29_gram503_right.bind (run row27686Orientation.signs 26 0x9230213032102173213032102173213032102173213032102173713275a121303210217321303210217321303210217321303210)) = box27686_29_gram515_run0 := by decide +kernel

theorem box27686_29_gram515_run : box27686_29_gram503_right.bind (run row27686Orientation.signs 26 0x9230213032102173213032102173213032102173213032102173713275a121303210217321303210217321303210217321303210) = box27686_29_gram515_run0 :=
  box27686_29_gram515_run0_eq

def box27686_29_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram515_run0 0 0 1 7 (-54092270618887) false).map Grid.toRows)
def box27686_29_gram515_left : Option (Grid 12) := box27686_29_gram515_leftRows.map Grid.ofRows
theorem box27686_29_gram515_left_eq : splitChild? row27686Orientation.signs box27686_29_gram515_run0 0 0 1 7 (-54092270618887) false = box27686_29_gram515_left := by decide +kernel

def box27686_29_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram515_run0 0 0 1 7 (-54092270618887) true).map Grid.toRows)
def box27686_29_gram515_right : Option (Grid 12) := box27686_29_gram515_rightRows.map Grid.ofRows
theorem box27686_29_gram515_right_eq : splitChild? row27686Orientation.signs box27686_29_gram515_run0 0 0 1 7 (-54092270618887) true = box27686_29_gram515_right := by decide +kernel

def box27686_29_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram515_left.bind (run row27686Orientation.signs 7 0x4031437143a7a974a471a3719731))).map Grid.toRows)
def box27686_29_gram516_run0 : Option (Grid 12) := box27686_29_gram516_run0Rows.map Grid.ofRows
theorem box27686_29_gram516_run0_eq : (box27686_29_gram515_left.bind (run row27686Orientation.signs 7 0x4031437143a7a974a471a3719731)) = box27686_29_gram516_run0 := by decide +kernel

theorem box27686_29_gram516_run : box27686_29_gram515_left.bind (run row27686Orientation.signs 7 0x4031437143a7a974a471a3719731) = box27686_29_gram516_run0 :=
  box27686_29_gram516_run0_eq

def box27686_29_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram516_run0 0 0 3 7 (-13858654528021) false).map Grid.toRows)
def box27686_29_gram516_left : Option (Grid 12) := box27686_29_gram516_leftRows.map Grid.ofRows
theorem box27686_29_gram516_left_eq : splitChild? row27686Orientation.signs box27686_29_gram516_run0 0 0 3 7 (-13858654528021) false = box27686_29_gram516_left := by decide +kernel

def box27686_29_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram516_run0 0 0 3 7 (-13858654528021) true).map Grid.toRows)
def box27686_29_gram516_right : Option (Grid 12) := box27686_29_gram516_rightRows.map Grid.ofRows
theorem box27686_29_gram516_right_eq : splitChild? row27686Orientation.signs box27686_29_gram516_run0 0 0 3 7 (-13858654528021) true = box27686_29_gram516_right := by decide +kernel

def box27686_29_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram502_right.bind (run row27686Orientation.signs 1 0x3270))).map Grid.toRows)
def box27686_29_gram538_run0 : Option (Grid 12) := box27686_29_gram538_run0Rows.map Grid.ofRows
theorem box27686_29_gram538_run0_eq : (box27686_29_gram502_right.bind (run row27686Orientation.signs 1 0x3270)) = box27686_29_gram538_run0 := by decide +kernel

theorem box27686_29_gram538_run : box27686_29_gram502_right.bind (run row27686Orientation.signs 1 0x3270) = box27686_29_gram538_run0 :=
  box27686_29_gram538_run0_eq

def box27686_29_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram538_run0 0 0 1 7 (-51827411798674) false).map Grid.toRows)
def box27686_29_gram538_left : Option (Grid 12) := box27686_29_gram538_leftRows.map Grid.ofRows
theorem box27686_29_gram538_left_eq : splitChild? row27686Orientation.signs box27686_29_gram538_run0 0 0 1 7 (-51827411798674) false = box27686_29_gram538_left := by decide +kernel

def box27686_29_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram538_run0 0 0 1 7 (-51827411798674) true).map Grid.toRows)
def box27686_29_gram538_right : Option (Grid 12) := box27686_29_gram538_rightRows.map Grid.ofRows
theorem box27686_29_gram538_right_eq : splitChild? row27686Orientation.signs box27686_29_gram538_run0 0 0 1 7 (-51827411798674) true = box27686_29_gram538_right := by decide +kernel

def box27686_29_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram538_left.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
def box27686_29_gram539_run0 : Option (Grid 12) := box27686_29_gram539_run0Rows.map Grid.ofRows
theorem box27686_29_gram539_run0_eq : (box27686_29_gram538_left.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_29_gram539_run0 := by decide +kernel

theorem box27686_29_gram539_run : box27686_29_gram538_left.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_29_gram539_run0 :=
  box27686_29_gram539_run0_eq

def box27686_29_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram539_run0 0 0 1 10 (96827986068339) false).map Grid.toRows)
def box27686_29_gram539_left : Option (Grid 12) := box27686_29_gram539_leftRows.map Grid.ofRows
theorem box27686_29_gram539_left_eq : splitChild? row27686Orientation.signs box27686_29_gram539_run0 0 0 1 10 (96827986068339) false = box27686_29_gram539_left := by decide +kernel

def box27686_29_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram539_run0 0 0 1 10 (96827986068339) true).map Grid.toRows)
def box27686_29_gram539_right : Option (Grid 12) := box27686_29_gram539_rightRows.map Grid.ofRows
theorem box27686_29_gram539_right_eq : splitChild? row27686Orientation.signs box27686_29_gram539_run0 0 0 1 10 (96827986068339) true = box27686_29_gram539_right := by decide +kernel

def box27686_29_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram539_right.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
def box27686_29_gram547_run0 : Option (Grid 12) := box27686_29_gram547_run0Rows.map Grid.ofRows
theorem box27686_29_gram547_run0_eq : (box27686_29_gram539_right.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_29_gram547_run0 := by decide +kernel

theorem box27686_29_gram547_run : box27686_29_gram539_right.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_29_gram547_run0 :=
  box27686_29_gram547_run0_eq

def box27686_29_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram547_run0 0 0 3 7 (9634827184666) false).map Grid.toRows)
def box27686_29_gram547_left : Option (Grid 12) := box27686_29_gram547_leftRows.map Grid.ofRows
theorem box27686_29_gram547_left_eq : splitChild? row27686Orientation.signs box27686_29_gram547_run0 0 0 3 7 (9634827184666) false = box27686_29_gram547_left := by decide +kernel

def box27686_29_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram547_run0 0 0 3 7 (9634827184666) true).map Grid.toRows)
def box27686_29_gram547_right : Option (Grid 12) := box27686_29_gram547_rightRows.map Grid.ofRows
theorem box27686_29_gram547_right_eq : splitChild? row27686Orientation.signs box27686_29_gram547_run0 0 0 3 7 (9634827184666) true = box27686_29_gram547_right := by decide +kernel

def box27686_29_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram538_right.bind (run row27686Orientation.signs 15 0x2173213032102173213032102173213032102130321087a32173a3712130))).map Grid.toRows)
def box27686_29_gram570_run0 : Option (Grid 12) := box27686_29_gram570_run0Rows.map Grid.ofRows
theorem box27686_29_gram570_run0_eq : (box27686_29_gram538_right.bind (run row27686Orientation.signs 15 0x2173213032102173213032102173213032102130321087a32173a3712130)) = box27686_29_gram570_run0 := by decide +kernel

theorem box27686_29_gram570_run : box27686_29_gram538_right.bind (run row27686Orientation.signs 15 0x2173213032102173213032102173213032102130321087a32173a3712130) = box27686_29_gram570_run0 :=
  box27686_29_gram570_run0_eq

def box27686_29_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram570_run0 0 0 1 10 (96827986068339) false).map Grid.toRows)
def box27686_29_gram570_left : Option (Grid 12) := box27686_29_gram570_leftRows.map Grid.ofRows
theorem box27686_29_gram570_left_eq : splitChild? row27686Orientation.signs box27686_29_gram570_run0 0 0 1 10 (96827986068339) false = box27686_29_gram570_left := by decide +kernel

def box27686_29_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram570_run0 0 0 1 10 (96827986068339) true).map Grid.toRows)
def box27686_29_gram570_right : Option (Grid 12) := box27686_29_gram570_rightRows.map Grid.ofRows
theorem box27686_29_gram570_right_eq : splitChild? row27686Orientation.signs box27686_29_gram570_run0 0 0 1 10 (96827986068339) true = box27686_29_gram570_right := by decide +kernel

theorem box27686_29_gram589_run : box27686_29_gram289_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram289_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram289_right

def box27686_29_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram289_right 0 0 3 7 (-25605395384364) false).map Grid.toRows)
def box27686_29_gram589_left : Option (Grid 12) := box27686_29_gram589_leftRows.map Grid.ofRows
theorem box27686_29_gram589_left_eq : splitChild? row27686Orientation.signs box27686_29_gram289_right 0 0 3 7 (-25605395384364) false = box27686_29_gram589_left := by decide +kernel

def box27686_29_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram289_right 0 0 3 7 (-25605395384364) true).map Grid.toRows)
def box27686_29_gram589_right : Option (Grid 12) := box27686_29_gram589_rightRows.map Grid.ofRows
theorem box27686_29_gram589_right_eq : splitChild? row27686Orientation.signs box27686_29_gram289_right 0 0 3 7 (-25605395384364) true = box27686_29_gram589_right := by decide +kernel

def box27686_29_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram589_left.bind (run row27686Orientation.signs 2 0x75a371a3))).map Grid.toRows)
def box27686_29_gram590_run0 : Option (Grid 12) := box27686_29_gram590_run0Rows.map Grid.ofRows
theorem box27686_29_gram590_run0_eq : (box27686_29_gram589_left.bind (run row27686Orientation.signs 2 0x75a371a3)) = box27686_29_gram590_run0 := by decide +kernel

theorem box27686_29_gram590_run : box27686_29_gram589_left.bind (run row27686Orientation.signs 2 0x75a371a3) = box27686_29_gram590_run0 :=
  box27686_29_gram590_run0_eq

def box27686_29_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram590_run0 0 0 1 10 (158881670066466) false).map Grid.toRows)
def box27686_29_gram590_left : Option (Grid 12) := box27686_29_gram590_leftRows.map Grid.ofRows
theorem box27686_29_gram590_left_eq : splitChild? row27686Orientation.signs box27686_29_gram590_run0 0 0 1 10 (158881670066466) false = box27686_29_gram590_left := by decide +kernel

def box27686_29_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram590_run0 0 0 1 10 (158881670066466) true).map Grid.toRows)
def box27686_29_gram590_right : Option (Grid 12) := box27686_29_gram590_rightRows.map Grid.ofRows
theorem box27686_29_gram590_right_eq : splitChild? row27686Orientation.signs box27686_29_gram590_run0 0 0 1 10 (158881670066466) true = box27686_29_gram590_right := by decide +kernel

theorem box27686_29_gram591_run : box27686_29_gram590_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram590_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram590_left

def box27686_29_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram590_left 0 0 1 7 (-82741685537641) false).map Grid.toRows)
def box27686_29_gram591_left : Option (Grid 12) := box27686_29_gram591_leftRows.map Grid.ofRows
theorem box27686_29_gram591_left_eq : splitChild? row27686Orientation.signs box27686_29_gram590_left 0 0 1 7 (-82741685537641) false = box27686_29_gram591_left := by decide +kernel

def box27686_29_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram590_left 0 0 1 7 (-82741685537641) true).map Grid.toRows)
def box27686_29_gram591_right : Option (Grid 12) := box27686_29_gram591_rightRows.map Grid.ofRows
theorem box27686_29_gram591_right_eq : splitChild? row27686Orientation.signs box27686_29_gram590_left 0 0 1 7 (-82741685537641) true = box27686_29_gram591_right := by decide +kernel

def box27686_29_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram591_left.bind (run row27686Orientation.signs 5 0x9541437575a154a1a471))).map Grid.toRows)
def box27686_29_gram592_run0 : Option (Grid 12) := box27686_29_gram592_run0Rows.map Grid.ofRows
theorem box27686_29_gram592_run0_eq : (box27686_29_gram591_left.bind (run row27686Orientation.signs 5 0x9541437575a154a1a471)) = box27686_29_gram592_run0 := by decide +kernel

theorem box27686_29_gram592_run : box27686_29_gram591_left.bind (run row27686Orientation.signs 5 0x9541437575a154a1a471) = box27686_29_gram592_run0 :=
  box27686_29_gram592_run0_eq

def box27686_29_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram592_run0 0 0 1 10 (139104971634819) false).map Grid.toRows)
def box27686_29_gram592_left : Option (Grid 12) := box27686_29_gram592_leftRows.map Grid.ofRows
theorem box27686_29_gram592_left_eq : splitChild? row27686Orientation.signs box27686_29_gram592_run0 0 0 1 10 (139104971634819) false = box27686_29_gram592_left := by decide +kernel

def box27686_29_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram592_run0 0 0 1 10 (139104971634819) true).map Grid.toRows)
def box27686_29_gram592_right : Option (Grid 12) := box27686_29_gram592_rightRows.map Grid.ofRows
theorem box27686_29_gram592_right_eq : splitChild? row27686Orientation.signs box27686_29_gram592_run0 0 0 1 10 (139104971634819) true = box27686_29_gram592_right := by decide +kernel

theorem box27686_29_gram657_run : box27686_29_gram589_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram589_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram589_right

def box27686_29_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram589_right 0 0 1 7 (-74327698933507) false).map Grid.toRows)
def box27686_29_gram657_left : Option (Grid 12) := box27686_29_gram657_leftRows.map Grid.ofRows
theorem box27686_29_gram657_left_eq : splitChild? row27686Orientation.signs box27686_29_gram589_right 0 0 1 7 (-74327698933507) false = box27686_29_gram657_left := by decide +kernel

def box27686_29_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram589_right 0 0 1 7 (-74327698933507) true).map Grid.toRows)
def box27686_29_gram657_right : Option (Grid 12) := box27686_29_gram657_rightRows.map Grid.ofRows
theorem box27686_29_gram657_right_eq : splitChild? row27686Orientation.signs box27686_29_gram589_right 0 0 1 7 (-74327698933507) true = box27686_29_gram657_right := by decide +kernel

theorem box27686_29_gram658_run : box27686_29_gram657_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram657_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram657_left

def box27686_29_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram657_left 0 0 1 10 (162954785172701) false).map Grid.toRows)
def box27686_29_gram658_left : Option (Grid 12) := box27686_29_gram658_leftRows.map Grid.ofRows
theorem box27686_29_gram658_left_eq : splitChild? row27686Orientation.signs box27686_29_gram657_left 0 0 1 10 (162954785172701) false = box27686_29_gram658_left := by decide +kernel

def box27686_29_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram657_left 0 0 1 10 (162954785172701) true).map Grid.toRows)
def box27686_29_gram658_right : Option (Grid 12) := box27686_29_gram658_rightRows.map Grid.ofRows
theorem box27686_29_gram658_right_eq : splitChild? row27686Orientation.signs box27686_29_gram657_left 0 0 1 10 (162954785172701) true = box27686_29_gram658_right := by decide +kernel

def box27686_29_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram658_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_29_gram659_run0 : Option (Grid 12) := box27686_29_gram659_run0Rows.map Grid.ofRows
theorem box27686_29_gram659_run0_eq : (box27686_29_gram658_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_29_gram659_run0 := by decide +kernel

theorem box27686_29_gram659_run : box27686_29_gram658_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_29_gram659_run0 :=
  box27686_29_gram659_run0_eq

def box27686_29_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram659_run0 0 0 3 7 (-2111913671677) false).map Grid.toRows)
def box27686_29_gram659_left : Option (Grid 12) := box27686_29_gram659_leftRows.map Grid.ofRows
theorem box27686_29_gram659_left_eq : splitChild? row27686Orientation.signs box27686_29_gram659_run0 0 0 3 7 (-2111913671677) false = box27686_29_gram659_left := by decide +kernel

def box27686_29_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram659_run0 0 0 3 7 (-2111913671677) true).map Grid.toRows)
def box27686_29_gram659_right : Option (Grid 12) := box27686_29_gram659_rightRows.map Grid.ofRows
theorem box27686_29_gram659_right_eq : splitChild? row27686Orientation.signs box27686_29_gram659_run0 0 0 3 7 (-2111913671677) true = box27686_29_gram659_right := by decide +kernel

def box27686_29_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram659_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
def box27686_29_gram660_run0 : Option (Grid 12) := box27686_29_gram660_run0Rows.map Grid.ofRows
theorem box27686_29_gram660_run0_eq : (box27686_29_gram659_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_29_gram660_run0 := by decide +kernel

theorem box27686_29_gram660_run : box27686_29_gram659_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_29_gram660_run0 :=
  box27686_29_gram660_run0_eq

def box27686_29_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram660_run0 0 0 1 7 (-96827986068340) false).map Grid.toRows)
def box27686_29_gram660_left : Option (Grid 12) := box27686_29_gram660_leftRows.map Grid.ofRows
theorem box27686_29_gram660_left_eq : splitChild? row27686Orientation.signs box27686_29_gram660_run0 0 0 1 7 (-96827986068340) false = box27686_29_gram660_left := by decide +kernel

def box27686_29_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram660_run0 0 0 1 7 (-96827986068340) true).map Grid.toRows)
def box27686_29_gram660_right : Option (Grid 12) := box27686_29_gram660_rightRows.map Grid.ofRows
theorem box27686_29_gram660_right_eq : splitChild? row27686Orientation.signs box27686_29_gram660_run0 0 0 1 7 (-96827986068340) true = box27686_29_gram660_right := by decide +kernel

def box27686_29_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram660_left.bind (run row27686Orientation.signs 9 0x923091434371a941954132704375a4715471))).map Grid.toRows)
def box27686_29_gram661_run0 : Option (Grid 12) := box27686_29_gram661_run0Rows.map Grid.ofRows
theorem box27686_29_gram661_run0_eq : (box27686_29_gram660_left.bind (run row27686Orientation.signs 9 0x923091434371a941954132704375a4715471)) = box27686_29_gram661_run0 := by decide +kernel

theorem box27686_29_gram661_run : box27686_29_gram660_left.bind (run row27686Orientation.signs 9 0x923091434371a941954132704375a4715471) = box27686_29_gram661_run0 :=
  box27686_29_gram661_run0_eq

def box27686_29_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram661_run0 0 0 1 10 (141141529187937) false).map Grid.toRows)
def box27686_29_gram661_left : Option (Grid 12) := box27686_29_gram661_leftRows.map Grid.ofRows
theorem box27686_29_gram661_left_eq : splitChild? row27686Orientation.signs box27686_29_gram661_run0 0 0 1 10 (141141529187937) false = box27686_29_gram661_left := by decide +kernel

def box27686_29_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram661_run0 0 0 1 10 (141141529187937) true).map Grid.toRows)
def box27686_29_gram661_right : Option (Grid 12) := box27686_29_gram661_rightRows.map Grid.ofRows
theorem box27686_29_gram661_right_eq : splitChild? row27686Orientation.signs box27686_29_gram661_run0 0 0 1 10 (141141529187937) true = box27686_29_gram661_right := by decide +kernel

theorem box27686_29_gram662_run : box27686_29_gram661_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram661_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram661_left

def box27686_29_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram661_left 0 0 3 7 (-13858654528021) false).map Grid.toRows)
def box27686_29_gram662_left : Option (Grid 12) := box27686_29_gram662_leftRows.map Grid.ofRows
theorem box27686_29_gram662_left_eq : splitChild? row27686Orientation.signs box27686_29_gram661_left 0 0 3 7 (-13858654528021) false = box27686_29_gram662_left := by decide +kernel

def box27686_29_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram661_left 0 0 3 7 (-13858654528021) true).map Grid.toRows)
def box27686_29_gram662_right : Option (Grid 12) := box27686_29_gram662_rightRows.map Grid.ofRows
theorem box27686_29_gram662_right_eq : splitChild? row27686Orientation.signs box27686_29_gram661_left 0 0 3 7 (-13858654528021) true = box27686_29_gram662_right := by decide +kernel

def box27686_29_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram661_right.bind (run row27686Orientation.signs 2 0x87a1a371))).map Grid.toRows)
def box27686_29_gram699_run0 : Option (Grid 12) := box27686_29_gram699_run0Rows.map Grid.ofRows
theorem box27686_29_gram699_run0_eq : (box27686_29_gram661_right.bind (run row27686Orientation.signs 2 0x87a1a371)) = box27686_29_gram699_run0 := by decide +kernel

theorem box27686_29_gram699_run : box27686_29_gram661_right.bind (run row27686Orientation.signs 2 0x87a1a371) = box27686_29_gram699_run0 :=
  box27686_29_gram699_run0_eq

def box27686_29_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram699_run0 0 0 3 7 (-13858654528021) false).map Grid.toRows)
def box27686_29_gram699_left : Option (Grid 12) := box27686_29_gram699_leftRows.map Grid.ofRows
theorem box27686_29_gram699_left_eq : splitChild? row27686Orientation.signs box27686_29_gram699_run0 0 0 3 7 (-13858654528021) false = box27686_29_gram699_left := by decide +kernel

def box27686_29_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram699_run0 0 0 3 7 (-13858654528021) true).map Grid.toRows)
def box27686_29_gram699_right : Option (Grid 12) := box27686_29_gram699_rightRows.map Grid.ofRows
theorem box27686_29_gram699_right_eq : splitChild? row27686Orientation.signs box27686_29_gram699_run0 0 0 3 7 (-13858654528021) true = box27686_29_gram699_right := by decide +kernel

def box27686_29_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram699_right.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
def box27686_29_gram719_run0 : Option (Grid 12) := box27686_29_gram719_run0Rows.map Grid.ofRows
theorem box27686_29_gram719_run0_eq : (box27686_29_gram699_right.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_29_gram719_run0 := by decide +kernel

theorem box27686_29_gram719_run : box27686_29_gram699_right.bind (run row27686Orientation.signs 1 0x87a3) = box27686_29_gram719_run0 :=
  box27686_29_gram719_run0_eq

def box27686_29_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram719_run0 0 0 1 7 (-108078129635757) false).map Grid.toRows)
def box27686_29_gram719_left : Option (Grid 12) := box27686_29_gram719_leftRows.map Grid.ofRows
theorem box27686_29_gram719_left_eq : splitChild? row27686Orientation.signs box27686_29_gram719_run0 0 0 1 7 (-108078129635757) false = box27686_29_gram719_left := by decide +kernel

def box27686_29_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram719_run0 0 0 1 7 (-108078129635757) true).map Grid.toRows)
def box27686_29_gram719_right : Option (Grid 12) := box27686_29_gram719_rightRows.map Grid.ofRows
theorem box27686_29_gram719_right_eq : splitChild? row27686Orientation.signs box27686_29_gram719_run0 0 0 1 7 (-108078129635757) true = box27686_29_gram719_right := by decide +kernel

def box27686_29_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram660_right.bind (run row27686Orientation.signs 7 0x9230a941954132704375a4715471))).map Grid.toRows)
def box27686_29_gram742_run0 : Option (Grid 12) := box27686_29_gram742_run0Rows.map Grid.ofRows
theorem box27686_29_gram742_run0_eq : (box27686_29_gram660_right.bind (run row27686Orientation.signs 7 0x9230a941954132704375a4715471)) = box27686_29_gram742_run0 := by decide +kernel

theorem box27686_29_gram742_run : box27686_29_gram660_right.bind (run row27686Orientation.signs 7 0x9230a941954132704375a4715471) = box27686_29_gram742_run0 :=
  box27686_29_gram742_run0_eq

def box27686_29_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram742_run0 0 0 1 10 (141141529187937) false).map Grid.toRows)
def box27686_29_gram742_left : Option (Grid 12) := box27686_29_gram742_leftRows.map Grid.ofRows
theorem box27686_29_gram742_left_eq : splitChild? row27686Orientation.signs box27686_29_gram742_run0 0 0 1 10 (141141529187937) false = box27686_29_gram742_left := by decide +kernel

def box27686_29_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram742_run0 0 0 1 10 (141141529187937) true).map Grid.toRows)
def box27686_29_gram742_right : Option (Grid 12) := box27686_29_gram742_rightRows.map Grid.ofRows
theorem box27686_29_gram742_right_eq : splitChild? row27686Orientation.signs box27686_29_gram742_run0 0 0 1 10 (141141529187937) true = box27686_29_gram742_right := by decide +kernel

def box27686_29_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram742_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_29_gram743_run0 : Option (Grid 12) := box27686_29_gram743_run0Rows.map Grid.ofRows
theorem box27686_29_gram743_run0_eq : (box27686_29_gram742_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_29_gram743_run0 := by decide +kernel

theorem box27686_29_gram743_run : box27686_29_gram742_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_29_gram743_run0 :=
  box27686_29_gram743_run0_eq

def box27686_29_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram743_run0 0 0 3 7 (-13858654528021) false).map Grid.toRows)
def box27686_29_gram743_left : Option (Grid 12) := box27686_29_gram743_leftRows.map Grid.ofRows
theorem box27686_29_gram743_left_eq : splitChild? row27686Orientation.signs box27686_29_gram743_run0 0 0 3 7 (-13858654528021) false = box27686_29_gram743_left := by decide +kernel

def box27686_29_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram743_run0 0 0 3 7 (-13858654528021) true).map Grid.toRows)
def box27686_29_gram743_right : Option (Grid 12) := box27686_29_gram743_rightRows.map Grid.ofRows
theorem box27686_29_gram743_right_eq : splitChild? row27686Orientation.signs box27686_29_gram743_run0 0 0 3 7 (-13858654528021) true = box27686_29_gram743_right := by decide +kernel

def box27686_29_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram743_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
def box27686_29_gram744_run0 : Option (Grid 12) := box27686_29_gram744_run0Rows.map Grid.ofRows
theorem box27686_29_gram744_run0_eq : (box27686_29_gram743_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_29_gram744_run0 := by decide +kernel

theorem box27686_29_gram744_run : box27686_29_gram743_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_29_gram744_run0 :=
  box27686_29_gram744_run0_eq

def box27686_29_gram744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram744_run0 0 0 1 7 (-85577842500924) false).map Grid.toRows)
def box27686_29_gram744_left : Option (Grid 12) := box27686_29_gram744_leftRows.map Grid.ofRows
theorem box27686_29_gram744_left_eq : splitChild? row27686Orientation.signs box27686_29_gram744_run0 0 0 1 7 (-85577842500924) false = box27686_29_gram744_left := by decide +kernel

def box27686_29_gram744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram744_run0 0 0 1 7 (-85577842500924) true).map Grid.toRows)
def box27686_29_gram744_right : Option (Grid 12) := box27686_29_gram744_rightRows.map Grid.ofRows
theorem box27686_29_gram744_right_eq : splitChild? row27686Orientation.signs box27686_29_gram744_run0 0 0 1 7 (-85577842500924) true = box27686_29_gram744_right := by decide +kernel

theorem box27686_29_gram773_run : box27686_29_gram743_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram743_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram743_right

def box27686_29_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram743_right 0 0 1 7 (-85577842500924) false).map Grid.toRows)
def box27686_29_gram773_left : Option (Grid 12) := box27686_29_gram773_leftRows.map Grid.ofRows
theorem box27686_29_gram773_left_eq : splitChild? row27686Orientation.signs box27686_29_gram743_right 0 0 1 7 (-85577842500924) false = box27686_29_gram773_left := by decide +kernel

def box27686_29_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram743_right 0 0 1 7 (-85577842500924) true).map Grid.toRows)
def box27686_29_gram773_right : Option (Grid 12) := box27686_29_gram773_rightRows.map Grid.ofRows
theorem box27686_29_gram773_right_eq : splitChild? row27686Orientation.signs box27686_29_gram743_right 0 0 1 7 (-85577842500924) true = box27686_29_gram773_right := by decide +kernel

def box27686_29_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram742_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_29_gram802_run0 : Option (Grid 12) := box27686_29_gram802_run0Rows.map Grid.ofRows
theorem box27686_29_gram802_run0_eq : (box27686_29_gram742_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_29_gram802_run0 := by decide +kernel

theorem box27686_29_gram802_run : box27686_29_gram742_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_29_gram802_run0 :=
  box27686_29_gram802_run0_eq

def box27686_29_gram802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram802_run0 0 0 3 7 (-13858654528021) false).map Grid.toRows)
def box27686_29_gram802_left : Option (Grid 12) := box27686_29_gram802_leftRows.map Grid.ofRows
theorem box27686_29_gram802_left_eq : splitChild? row27686Orientation.signs box27686_29_gram802_run0 0 0 3 7 (-13858654528021) false = box27686_29_gram802_left := by decide +kernel

def box27686_29_gram802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram802_run0 0 0 3 7 (-13858654528021) true).map Grid.toRows)
def box27686_29_gram802_right : Option (Grid 12) := box27686_29_gram802_rightRows.map Grid.ofRows
theorem box27686_29_gram802_right_eq : splitChild? row27686Orientation.signs box27686_29_gram802_run0 0 0 3 7 (-13858654528021) true = box27686_29_gram802_right := by decide +kernel

theorem box27686_29_gram825_run : box27686_29_gram659_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram659_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram659_right

def box27686_29_gram825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram659_right 0 0 1 7 (-96827986068340) false).map Grid.toRows)
def box27686_29_gram825_left : Option (Grid 12) := box27686_29_gram825_leftRows.map Grid.ofRows
theorem box27686_29_gram825_left_eq : splitChild? row27686Orientation.signs box27686_29_gram659_right 0 0 1 7 (-96827986068340) false = box27686_29_gram825_left := by decide +kernel

def box27686_29_gram825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram659_right 0 0 1 7 (-96827986068340) true).map Grid.toRows)
def box27686_29_gram825_right : Option (Grid 12) := box27686_29_gram825_rightRows.map Grid.ofRows
theorem box27686_29_gram825_right_eq : splitChild? row27686Orientation.signs box27686_29_gram659_right 0 0 1 7 (-96827986068340) true = box27686_29_gram825_right := by decide +kernel

def box27686_29_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram825_left.bind (run row27686Orientation.signs 3 0x4375a4715471))).map Grid.toRows)
def box27686_29_gram826_run0 : Option (Grid 12) := box27686_29_gram826_run0Rows.map Grid.ofRows
theorem box27686_29_gram826_run0_eq : (box27686_29_gram825_left.bind (run row27686Orientation.signs 3 0x4375a4715471)) = box27686_29_gram826_run0 := by decide +kernel

theorem box27686_29_gram826_run : box27686_29_gram825_left.bind (run row27686Orientation.signs 3 0x4375a4715471) = box27686_29_gram826_run0 :=
  box27686_29_gram826_run0_eq

def box27686_29_gram826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram826_run0 0 0 1 10 (141141529187937) false).map Grid.toRows)
def box27686_29_gram826_left : Option (Grid 12) := box27686_29_gram826_leftRows.map Grid.ofRows
theorem box27686_29_gram826_left_eq : splitChild? row27686Orientation.signs box27686_29_gram826_run0 0 0 1 10 (141141529187937) false = box27686_29_gram826_left := by decide +kernel

def box27686_29_gram826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram826_run0 0 0 1 10 (141141529187937) true).map Grid.toRows)
def box27686_29_gram826_right : Option (Grid 12) := box27686_29_gram826_rightRows.map Grid.ofRows
theorem box27686_29_gram826_right_eq : splitChild? row27686Orientation.signs box27686_29_gram826_run0 0 0 1 10 (141141529187937) true = box27686_29_gram826_right := by decide +kernel

def box27686_29_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram826_right.bind (run row27686Orientation.signs 1 0x9541))).map Grid.toRows)
def box27686_29_gram850_run0 : Option (Grid 12) := box27686_29_gram850_run0Rows.map Grid.ofRows
theorem box27686_29_gram850_run0_eq : (box27686_29_gram826_right.bind (run row27686Orientation.signs 1 0x9541)) = box27686_29_gram850_run0 := by decide +kernel

theorem box27686_29_gram850_run : box27686_29_gram826_right.bind (run row27686Orientation.signs 1 0x9541) = box27686_29_gram850_run0 :=
  box27686_29_gram850_run0_eq

def box27686_29_gram850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram850_run0 0 0 3 7 (9634827184666) false).map Grid.toRows)
def box27686_29_gram850_left : Option (Grid 12) := box27686_29_gram850_leftRows.map Grid.ofRows
theorem box27686_29_gram850_left_eq : splitChild? row27686Orientation.signs box27686_29_gram850_run0 0 0 3 7 (9634827184666) false = box27686_29_gram850_left := by decide +kernel

def box27686_29_gram850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram850_run0 0 0 3 7 (9634827184666) true).map Grid.toRows)
def box27686_29_gram850_right : Option (Grid 12) := box27686_29_gram850_rightRows.map Grid.ofRows
theorem box27686_29_gram850_right_eq : splitChild? row27686Orientation.signs box27686_29_gram850_run0 0 0 3 7 (9634827184666) true = box27686_29_gram850_right := by decide +kernel

def box27686_29_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram825_right.bind (run row27686Orientation.signs 5 0x9230327043a7a471a371))).map Grid.toRows)
def box27686_29_gram889_run0 : Option (Grid 12) := box27686_29_gram889_run0Rows.map Grid.ofRows
theorem box27686_29_gram889_run0_eq : (box27686_29_gram825_right.bind (run row27686Orientation.signs 5 0x9230327043a7a471a371)) = box27686_29_gram889_run0 := by decide +kernel

theorem box27686_29_gram889_run : box27686_29_gram825_right.bind (run row27686Orientation.signs 5 0x9230327043a7a471a371) = box27686_29_gram889_run0 :=
  box27686_29_gram889_run0_eq

def box27686_29_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram889_run0 0 0 1 10 (141141529187937) false).map Grid.toRows)
def box27686_29_gram889_left : Option (Grid 12) := box27686_29_gram889_leftRows.map Grid.ofRows
theorem box27686_29_gram889_left_eq : splitChild? row27686Orientation.signs box27686_29_gram889_run0 0 0 1 10 (141141529187937) false = box27686_29_gram889_left := by decide +kernel

def box27686_29_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram889_run0 0 0 1 10 (141141529187937) true).map Grid.toRows)
def box27686_29_gram889_right : Option (Grid 12) := box27686_29_gram889_rightRows.map Grid.ofRows
theorem box27686_29_gram889_right_eq : splitChild? row27686Orientation.signs box27686_29_gram889_run0 0 0 1 10 (141141529187937) true = box27686_29_gram889_right := by decide +kernel

def box27686_29_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram889_left.bind (run row27686Orientation.signs 3 0x954154a1a941))).map Grid.toRows)
def box27686_29_gram890_run0 : Option (Grid 12) := box27686_29_gram890_run0Rows.map Grid.ofRows
theorem box27686_29_gram890_run0_eq : (box27686_29_gram889_left.bind (run row27686Orientation.signs 3 0x954154a1a941)) = box27686_29_gram890_run0 := by decide +kernel

theorem box27686_29_gram890_run : box27686_29_gram889_left.bind (run row27686Orientation.signs 3 0x954154a1a941) = box27686_29_gram890_run0 :=
  box27686_29_gram890_run0_eq

def box27686_29_gram890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram890_run0 0 0 3 7 (9634827184666) false).map Grid.toRows)
def box27686_29_gram890_left : Option (Grid 12) := box27686_29_gram890_leftRows.map Grid.ofRows
theorem box27686_29_gram890_left_eq : splitChild? row27686Orientation.signs box27686_29_gram890_run0 0 0 3 7 (9634827184666) false = box27686_29_gram890_left := by decide +kernel

def box27686_29_gram890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram890_run0 0 0 3 7 (9634827184666) true).map Grid.toRows)
def box27686_29_gram890_right : Option (Grid 12) := box27686_29_gram890_rightRows.map Grid.ofRows
theorem box27686_29_gram890_right_eq : splitChild? row27686Orientation.signs box27686_29_gram890_run0 0 0 3 7 (9634827184666) true = box27686_29_gram890_right := by decide +kernel

theorem box27686_29_gram891_run : box27686_29_gram890_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram890_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram890_left

def box27686_29_gram891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram890_left 0 0 1 7 (-85577842500924) false).map Grid.toRows)
def box27686_29_gram891_left : Option (Grid 12) := box27686_29_gram891_leftRows.map Grid.ofRows
theorem box27686_29_gram891_left_eq : splitChild? row27686Orientation.signs box27686_29_gram890_left 0 0 1 7 (-85577842500924) false = box27686_29_gram891_left := by decide +kernel

def box27686_29_gram891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram890_left 0 0 1 7 (-85577842500924) true).map Grid.toRows)
def box27686_29_gram891_right : Option (Grid 12) := box27686_29_gram891_rightRows.map Grid.ofRows
theorem box27686_29_gram891_right_eq : splitChild? row27686Orientation.signs box27686_29_gram890_left 0 0 1 7 (-85577842500924) true = box27686_29_gram891_right := by decide +kernel

theorem box27686_29_gram916_run : box27686_29_gram890_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram890_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram890_right

def box27686_29_gram916_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram890_right 0 0 1 7 (-85577842500924) false).map Grid.toRows)
def box27686_29_gram916_left : Option (Grid 12) := box27686_29_gram916_leftRows.map Grid.ofRows
theorem box27686_29_gram916_left_eq : splitChild? row27686Orientation.signs box27686_29_gram890_right 0 0 1 7 (-85577842500924) false = box27686_29_gram916_left := by decide +kernel

def box27686_29_gram916_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram890_right 0 0 1 7 (-85577842500924) true).map Grid.toRows)
def box27686_29_gram916_right : Option (Grid 12) := box27686_29_gram916_rightRows.map Grid.ofRows
theorem box27686_29_gram916_right_eq : splitChild? row27686Orientation.signs box27686_29_gram890_right 0 0 1 7 (-85577842500924) true = box27686_29_gram916_right := by decide +kernel

def box27686_29_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram889_right.bind (run row27686Orientation.signs 4 0x954154a1a471a931))).map Grid.toRows)
def box27686_29_gram937_run0 : Option (Grid 12) := box27686_29_gram937_run0Rows.map Grid.ofRows
theorem box27686_29_gram937_run0_eq : (box27686_29_gram889_right.bind (run row27686Orientation.signs 4 0x954154a1a471a931)) = box27686_29_gram937_run0 := by decide +kernel

theorem box27686_29_gram937_run : box27686_29_gram889_right.bind (run row27686Orientation.signs 4 0x954154a1a471a931) = box27686_29_gram937_run0 :=
  box27686_29_gram937_run0_eq

def box27686_29_gram937_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram937_run0 0 0 3 7 (9634827184666) false).map Grid.toRows)
def box27686_29_gram937_left : Option (Grid 12) := box27686_29_gram937_leftRows.map Grid.ofRows
theorem box27686_29_gram937_left_eq : splitChild? row27686Orientation.signs box27686_29_gram937_run0 0 0 3 7 (9634827184666) false = box27686_29_gram937_left := by decide +kernel

def box27686_29_gram937_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram937_run0 0 0 3 7 (9634827184666) true).map Grid.toRows)
def box27686_29_gram937_right : Option (Grid 12) := box27686_29_gram937_rightRows.map Grid.ofRows
theorem box27686_29_gram937_right_eq : splitChild? row27686Orientation.signs box27686_29_gram937_run0 0 0 3 7 (9634827184666) true = box27686_29_gram937_right := by decide +kernel

def box27686_29_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram937_right.bind (run row27686Orientation.signs 3 0x87a3a3414371))).map Grid.toRows)
def box27686_29_gram955_run0 : Option (Grid 12) := box27686_29_gram955_run0Rows.map Grid.ofRows
theorem box27686_29_gram955_run0_eq : (box27686_29_gram937_right.bind (run row27686Orientation.signs 3 0x87a3a3414371)) = box27686_29_gram955_run0 := by decide +kernel

theorem box27686_29_gram955_run : box27686_29_gram937_right.bind (run row27686Orientation.signs 3 0x87a3a3414371) = box27686_29_gram955_run0 :=
  box27686_29_gram955_run0_eq

def box27686_29_gram955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram955_run0 0 0 1 7 (-85577842500924) false).map Grid.toRows)
def box27686_29_gram955_left : Option (Grid 12) := box27686_29_gram955_leftRows.map Grid.ofRows
theorem box27686_29_gram955_left_eq : splitChild? row27686Orientation.signs box27686_29_gram955_run0 0 0 1 7 (-85577842500924) false = box27686_29_gram955_left := by decide +kernel

def box27686_29_gram955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram955_run0 0 0 1 7 (-85577842500924) true).map Grid.toRows)
def box27686_29_gram955_right : Option (Grid 12) := box27686_29_gram955_rightRows.map Grid.ofRows
theorem box27686_29_gram955_right_eq : splitChild? row27686Orientation.signs box27686_29_gram955_run0 0 0 1 7 (-85577842500924) true = box27686_29_gram955_right := by decide +kernel

def box27686_29_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram657_right.bind (run row27686Orientation.signs 3 0x7032a1737031))).map Grid.toRows)
def box27686_29_gram981_run0 : Option (Grid 12) := box27686_29_gram981_run0Rows.map Grid.ofRows
theorem box27686_29_gram981_run0_eq : (box27686_29_gram657_right.bind (run row27686Orientation.signs 3 0x7032a1737031)) = box27686_29_gram981_run0 := by decide +kernel

theorem box27686_29_gram981_run : box27686_29_gram657_right.bind (run row27686Orientation.signs 3 0x7032a1737031) = box27686_29_gram981_run0 :=
  box27686_29_gram981_run0_eq

def box27686_29_gram981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram981_run0 0 0 1 10 (147302445329631) false).map Grid.toRows)
def box27686_29_gram981_left : Option (Grid 12) := box27686_29_gram981_leftRows.map Grid.ofRows
theorem box27686_29_gram981_left_eq : splitChild? row27686Orientation.signs box27686_29_gram981_run0 0 0 1 10 (147302445329631) false = box27686_29_gram981_left := by decide +kernel

def box27686_29_gram981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram981_run0 0 0 1 10 (147302445329631) true).map Grid.toRows)
def box27686_29_gram981_right : Option (Grid 12) := box27686_29_gram981_rightRows.map Grid.ofRows
theorem box27686_29_gram981_right_eq : splitChild? row27686Orientation.signs box27686_29_gram981_run0 0 0 1 10 (147302445329631) true = box27686_29_gram981_right := by decide +kernel

theorem box27686_29_gram982_run : box27686_29_gram981_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram981_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram981_left

def box27686_29_gram982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram981_left 0 0 3 7 (-2111913671677) false).map Grid.toRows)
def box27686_29_gram982_left : Option (Grid 12) := box27686_29_gram982_leftRows.map Grid.ofRows
theorem box27686_29_gram982_left_eq : splitChild? row27686Orientation.signs box27686_29_gram981_left 0 0 3 7 (-2111913671677) false = box27686_29_gram982_left := by decide +kernel

def box27686_29_gram982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram981_left 0 0 3 7 (-2111913671677) true).map Grid.toRows)
def box27686_29_gram982_right : Option (Grid 12) := box27686_29_gram982_rightRows.map Grid.ofRows
theorem box27686_29_gram982_right_eq : splitChild? row27686Orientation.signs box27686_29_gram981_left 0 0 3 7 (-2111913671677) true = box27686_29_gram982_right := by decide +kernel

def box27686_29_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram982_left.bind (run row27686Orientation.signs 24 0x2130321021732130321043a7217375a1a4712130321021303210217321303210217321303210213075a32173a3713270))).map Grid.toRows)
def box27686_29_gram983_run0 : Option (Grid 12) := box27686_29_gram983_run0Rows.map Grid.ofRows
theorem box27686_29_gram983_run0_eq : (box27686_29_gram982_left.bind (run row27686Orientation.signs 24 0x2130321021732130321043a7217375a1a4712130321021303210217321303210217321303210213075a32173a3713270)) = box27686_29_gram983_run0 := by decide +kernel

theorem box27686_29_gram983_run : box27686_29_gram982_left.bind (run row27686Orientation.signs 24 0x2130321021732130321043a7217375a1a4712130321021303210217321303210217321303210213075a32173a3713270) = box27686_29_gram983_run0 :=
  box27686_29_gram983_run0_eq

def box27686_29_gram983_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram983_run0 0 0 1 7 (-54089766779855) false).map Grid.toRows)
def box27686_29_gram983_left : Option (Grid 12) := box27686_29_gram983_leftRows.map Grid.ofRows
theorem box27686_29_gram983_left_eq : splitChild? row27686Orientation.signs box27686_29_gram983_run0 0 0 1 7 (-54089766779855) false = box27686_29_gram983_left := by decide +kernel

def box27686_29_gram983_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram983_run0 0 0 1 7 (-54089766779855) true).map Grid.toRows)
def box27686_29_gram983_right : Option (Grid 12) := box27686_29_gram983_rightRows.map Grid.ofRows
theorem box27686_29_gram983_right_eq : splitChild? row27686Orientation.signs box27686_29_gram983_run0 0 0 1 7 (-54089766779855) true = box27686_29_gram983_right := by decide +kernel

def box27686_29_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram983_left.bind (run row27686Orientation.signs 6 0x4031a9746372437197319230))).map Grid.toRows)
def box27686_29_gram984_run0 : Option (Grid 12) := box27686_29_gram984_run0Rows.map Grid.ofRows
theorem box27686_29_gram984_run0_eq : (box27686_29_gram983_left.bind (run row27686Orientation.signs 6 0x4031a9746372437197319230)) = box27686_29_gram984_run0 := by decide +kernel

theorem box27686_29_gram984_run : box27686_29_gram983_left.bind (run row27686Orientation.signs 6 0x4031a9746372437197319230) = box27686_29_gram984_run0 :=
  box27686_29_gram984_run0_eq

def box27686_29_gram984_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram984_run0 0 0 1 10 (133315359266402) false).map Grid.toRows)
def box27686_29_gram984_left : Option (Grid 12) := box27686_29_gram984_leftRows.map Grid.ofRows
theorem box27686_29_gram984_left_eq : splitChild? row27686Orientation.signs box27686_29_gram984_run0 0 0 1 10 (133315359266402) false = box27686_29_gram984_left := by decide +kernel

def box27686_29_gram984_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram984_run0 0 0 1 10 (133315359266402) true).map Grid.toRows)
def box27686_29_gram984_right : Option (Grid 12) := box27686_29_gram984_rightRows.map Grid.ofRows
theorem box27686_29_gram984_right_eq : splitChild? row27686Orientation.signs box27686_29_gram984_run0 0 0 1 10 (133315359266402) true = box27686_29_gram984_right := by decide +kernel

theorem box27686_29_gram985_run : box27686_29_gram984_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram984_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram984_left

def box27686_29_gram985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram984_left 0 0 3 7 (-13858654528021) false).map Grid.toRows)
def box27686_29_gram985_left : Option (Grid 12) := box27686_29_gram985_leftRows.map Grid.ofRows
theorem box27686_29_gram985_left_eq : splitChild? row27686Orientation.signs box27686_29_gram984_left 0 0 3 7 (-13858654528021) false = box27686_29_gram985_left := by decide +kernel

def box27686_29_gram985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram984_left 0 0 3 7 (-13858654528021) true).map Grid.toRows)
def box27686_29_gram985_right : Option (Grid 12) := box27686_29_gram985_rightRows.map Grid.ofRows
theorem box27686_29_gram985_right_eq : splitChild? row27686Orientation.signs box27686_29_gram984_left 0 0 3 7 (-13858654528021) true = box27686_29_gram985_right := by decide +kernel

def box27686_29_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram982_right.bind (run row27686Orientation.signs 1 0x3270))).map Grid.toRows)
def box27686_29_gram1012_run0 : Option (Grid 12) := box27686_29_gram1012_run0Rows.map Grid.ofRows
theorem box27686_29_gram1012_run0_eq : (box27686_29_gram982_right.bind (run row27686Orientation.signs 1 0x3270)) = box27686_29_gram1012_run0 := by decide +kernel

theorem box27686_29_gram1012_run : box27686_29_gram982_right.bind (run row27686Orientation.signs 1 0x3270) = box27686_29_gram1012_run0 :=
  box27686_29_gram1012_run0_eq

def box27686_29_gram1012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1012_run0 0 0 1 7 (-51827411798674) false).map Grid.toRows)
def box27686_29_gram1012_left : Option (Grid 12) := box27686_29_gram1012_leftRows.map Grid.ofRows
theorem box27686_29_gram1012_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1012_run0 0 0 1 7 (-51827411798674) false = box27686_29_gram1012_left := by decide +kernel

def box27686_29_gram1012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1012_run0 0 0 1 7 (-51827411798674) true).map Grid.toRows)
def box27686_29_gram1012_right : Option (Grid 12) := box27686_29_gram1012_rightRows.map Grid.ofRows
theorem box27686_29_gram1012_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1012_run0 0 0 1 7 (-51827411798674) true = box27686_29_gram1012_right := by decide +kernel

def box27686_29_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1012_left.bind (run row27686Orientation.signs 11 0x32102173a93192302130321043a72173a471a3712130))).map Grid.toRows)
def box27686_29_gram1013_run0 : Option (Grid 12) := box27686_29_gram1013_run0Rows.map Grid.ofRows
theorem box27686_29_gram1013_run0_eq : (box27686_29_gram1012_left.bind (run row27686Orientation.signs 11 0x32102173a93192302130321043a72173a471a3712130)) = box27686_29_gram1013_run0 := by decide +kernel

theorem box27686_29_gram1013_run : box27686_29_gram1012_left.bind (run row27686Orientation.signs 11 0x32102173a93192302130321043a72173a471a3712130) = box27686_29_gram1013_run0 :=
  box27686_29_gram1013_run0_eq

def box27686_29_gram1013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1013_run0 0 0 1 10 (133315359266402) false).map Grid.toRows)
def box27686_29_gram1013_left : Option (Grid 12) := box27686_29_gram1013_leftRows.map Grid.ofRows
theorem box27686_29_gram1013_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1013_run0 0 0 1 10 (133315359266402) false = box27686_29_gram1013_left := by decide +kernel

def box27686_29_gram1013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1013_run0 0 0 1 10 (133315359266402) true).map Grid.toRows)
def box27686_29_gram1013_right : Option (Grid 12) := box27686_29_gram1013_rightRows.map Grid.ofRows
theorem box27686_29_gram1013_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1013_run0 0 0 1 10 (133315359266402) true = box27686_29_gram1013_right := by decide +kernel

theorem box27686_29_gram1014_run : box27686_29_gram1013_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1013_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1013_left

def box27686_29_gram1014_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1013_left 0 0 3 7 (9634827184666) false).map Grid.toRows)
def box27686_29_gram1014_left : Option (Grid 12) := box27686_29_gram1014_leftRows.map Grid.ofRows
theorem box27686_29_gram1014_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1013_left 0 0 3 7 (9634827184666) false = box27686_29_gram1014_left := by decide +kernel

def box27686_29_gram1014_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1013_left 0 0 3 7 (9634827184666) true).map Grid.toRows)
def box27686_29_gram1014_right : Option (Grid 12) := box27686_29_gram1014_rightRows.map Grid.ofRows
theorem box27686_29_gram1014_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1013_left 0 0 3 7 (9634827184666) true = box27686_29_gram1014_right := by decide +kernel

def box27686_29_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1014_left.bind (run row27686Orientation.signs 10 0x2130321021733210213063203210217360727031))).map Grid.toRows)
def box27686_29_gram1015_run0 : Option (Grid 12) := box27686_29_gram1015_run0Rows.map Grid.ofRows
theorem box27686_29_gram1015_run0_eq : (box27686_29_gram1014_left.bind (run row27686Orientation.signs 10 0x2130321021733210213063203210217360727031)) = box27686_29_gram1015_run0 := by decide +kernel

theorem box27686_29_gram1015_run : box27686_29_gram1014_left.bind (run row27686Orientation.signs 10 0x2130321021733210213063203210217360727031) = box27686_29_gram1015_run0 :=
  box27686_29_gram1015_run0_eq

def box27686_29_gram1015_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1015_run0 0 0 1 7 (-63077555366091) false).map Grid.toRows)
def box27686_29_gram1015_left : Option (Grid 12) := box27686_29_gram1015_leftRows.map Grid.ofRows
theorem box27686_29_gram1015_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1015_run0 0 0 1 7 (-63077555366091) false = box27686_29_gram1015_left := by decide +kernel

def box27686_29_gram1015_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1015_run0 0 0 1 7 (-63077555366091) true).map Grid.toRows)
def box27686_29_gram1015_right : Option (Grid 12) := box27686_29_gram1015_rightRows.map Grid.ofRows
theorem box27686_29_gram1015_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1015_run0 0 0 1 7 (-63077555366091) true = box27686_29_gram1015_right := by decide +kernel

def box27686_29_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1014_right.bind (run row27686Orientation.signs 1 0x2173))).map Grid.toRows)
def box27686_29_gram1030_run0 : Option (Grid 12) := box27686_29_gram1030_run0Rows.map Grid.ofRows
theorem box27686_29_gram1030_run0_eq : (box27686_29_gram1014_right.bind (run row27686Orientation.signs 1 0x2173)) = box27686_29_gram1030_run0 := by decide +kernel

theorem box27686_29_gram1030_run : box27686_29_gram1014_right.bind (run row27686Orientation.signs 1 0x2173) = box27686_29_gram1030_run0 :=
  box27686_29_gram1030_run0_eq

def box27686_29_gram1030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1030_run0 0 0 1 7 (-63077555366091) false).map Grid.toRows)
def box27686_29_gram1030_left : Option (Grid 12) := box27686_29_gram1030_leftRows.map Grid.ofRows
theorem box27686_29_gram1030_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1030_run0 0 0 1 7 (-63077555366091) false = box27686_29_gram1030_left := by decide +kernel

def box27686_29_gram1030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1030_run0 0 0 1 7 (-63077555366091) true).map Grid.toRows)
def box27686_29_gram1030_right : Option (Grid 12) := box27686_29_gram1030_rightRows.map Grid.ofRows
theorem box27686_29_gram1030_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1030_run0 0 0 1 7 (-63077555366091) true = box27686_29_gram1030_right := by decide +kernel

def box27686_29_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1013_right.bind (run row27686Orientation.signs 4 0x5031537187a175a1))).map Grid.toRows)
def box27686_29_gram1049_run0 : Option (Grid 12) := box27686_29_gram1049_run0Rows.map Grid.ofRows
theorem box27686_29_gram1049_run0_eq : (box27686_29_gram1013_right.bind (run row27686Orientation.signs 4 0x5031537187a175a1)) = box27686_29_gram1049_run0 := by decide +kernel

theorem box27686_29_gram1049_run : box27686_29_gram1013_right.bind (run row27686Orientation.signs 4 0x5031537187a175a1) = box27686_29_gram1049_run0 :=
  box27686_29_gram1049_run0_eq

def box27686_29_gram1049_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1049_run0 0 0 3 7 (9634827184666) false).map Grid.toRows)
def box27686_29_gram1049_left : Option (Grid 12) := box27686_29_gram1049_leftRows.map Grid.ofRows
theorem box27686_29_gram1049_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1049_run0 0 0 3 7 (9634827184666) false = box27686_29_gram1049_left := by decide +kernel

def box27686_29_gram1049_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1049_run0 0 0 3 7 (9634827184666) true).map Grid.toRows)
def box27686_29_gram1049_right : Option (Grid 12) := box27686_29_gram1049_rightRows.map Grid.ofRows
theorem box27686_29_gram1049_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1049_run0 0 0 3 7 (9634827184666) true = box27686_29_gram1049_right := by decide +kernel

def box27686_29_gram1059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1049_right.bind (run row27686Orientation.signs 8 0x63203210217360522130321052732173))).map Grid.toRows)
def box27686_29_gram1059_run0 : Option (Grid 12) := box27686_29_gram1059_run0Rows.map Grid.ofRows
theorem box27686_29_gram1059_run0_eq : (box27686_29_gram1049_right.bind (run row27686Orientation.signs 8 0x63203210217360522130321052732173)) = box27686_29_gram1059_run0 := by decide +kernel

theorem box27686_29_gram1059_run : box27686_29_gram1049_right.bind (run row27686Orientation.signs 8 0x63203210217360522130321052732173) = box27686_29_gram1059_run0 :=
  box27686_29_gram1059_run0_eq

def box27686_29_gram1059_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1059_run0 0 0 1 7 (-63077555366091) false).map Grid.toRows)
def box27686_29_gram1059_left : Option (Grid 12) := box27686_29_gram1059_leftRows.map Grid.ofRows
theorem box27686_29_gram1059_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1059_run0 0 0 1 7 (-63077555366091) false = box27686_29_gram1059_left := by decide +kernel

def box27686_29_gram1059_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1059_run0 0 0 1 7 (-63077555366091) true).map Grid.toRows)
def box27686_29_gram1059_right : Option (Grid 12) := box27686_29_gram1059_rightRows.map Grid.ofRows
theorem box27686_29_gram1059_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1059_run0 0 0 1 7 (-63077555366091) true = box27686_29_gram1059_right := by decide +kernel

def box27686_29_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1012_right.bind (run row27686Orientation.signs 18 0x2173a653635252735371923021306320321021737653213032102173607275a170312130))).map Grid.toRows)
def box27686_29_gram1074_run0 : Option (Grid 12) := box27686_29_gram1074_run0Rows.map Grid.ofRows
theorem box27686_29_gram1074_run0_eq : (box27686_29_gram1012_right.bind (run row27686Orientation.signs 18 0x2173a653635252735371923021306320321021737653213032102173607275a170312130)) = box27686_29_gram1074_run0 := by decide +kernel

theorem box27686_29_gram1074_run : box27686_29_gram1012_right.bind (run row27686Orientation.signs 18 0x2173a653635252735371923021306320321021737653213032102173607275a170312130) = box27686_29_gram1074_run0 :=
  box27686_29_gram1074_run0_eq

def box27686_29_gram1074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1074_run0 0 0 1 10 (133315359266402) false).map Grid.toRows)
def box27686_29_gram1074_left : Option (Grid 12) := box27686_29_gram1074_leftRows.map Grid.ofRows
theorem box27686_29_gram1074_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1074_run0 0 0 1 10 (133315359266402) false = box27686_29_gram1074_left := by decide +kernel

def box27686_29_gram1074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1074_run0 0 0 1 10 (133315359266402) true).map Grid.toRows)
def box27686_29_gram1074_right : Option (Grid 12) := box27686_29_gram1074_rightRows.map Grid.ofRows
theorem box27686_29_gram1074_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1074_run0 0 0 1 10 (133315359266402) true = box27686_29_gram1074_right := by decide +kernel

def box27686_29_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1074_left.bind (run row27686Orientation.signs 4 0x321061a521303210))).map Grid.toRows)
def box27686_29_gram1075_run0 : Option (Grid 12) := box27686_29_gram1075_run0Rows.map Grid.ofRows
theorem box27686_29_gram1075_run0_eq : (box27686_29_gram1074_left.bind (run row27686Orientation.signs 4 0x321061a521303210)) = box27686_29_gram1075_run0 := by decide +kernel

theorem box27686_29_gram1075_run : box27686_29_gram1074_left.bind (run row27686Orientation.signs 4 0x321061a521303210) = box27686_29_gram1075_run0 :=
  box27686_29_gram1075_run0_eq

def box27686_29_gram1075_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1075_run0 0 0 3 7 (9634827184666) false).map Grid.toRows)
def box27686_29_gram1075_left : Option (Grid 12) := box27686_29_gram1075_leftRows.map Grid.ofRows
theorem box27686_29_gram1075_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1075_run0 0 0 3 7 (9634827184666) false = box27686_29_gram1075_left := by decide +kernel

def box27686_29_gram1075_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1075_run0 0 0 3 7 (9634827184666) true).map Grid.toRows)
def box27686_29_gram1075_right : Option (Grid 12) := box27686_29_gram1075_rightRows.map Grid.ofRows
theorem box27686_29_gram1075_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1075_run0 0 0 3 7 (9634827184666) true = box27686_29_gram1075_right := by decide +kernel

theorem box27686_29_gram1102_run : box27686_29_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram0_right

def box27686_29_gram1102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram0_right 0 0 3 7 (115355494891758) false).map Grid.toRows)
def box27686_29_gram1102_left : Option (Grid 12) := box27686_29_gram1102_leftRows.map Grid.ofRows
theorem box27686_29_gram1102_left_eq : splitChild? row27686Orientation.signs box27686_29_gram0_right 0 0 3 7 (115355494891758) false = box27686_29_gram1102_left := by decide +kernel

def box27686_29_gram1102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram0_right 0 0 3 7 (115355494891758) true).map Grid.toRows)
def box27686_29_gram1102_right : Option (Grid 12) := box27686_29_gram1102_rightRows.map Grid.ofRows
theorem box27686_29_gram1102_right_eq : splitChild? row27686Orientation.signs box27686_29_gram0_right 0 0 3 7 (115355494891758) true = box27686_29_gram1102_right := by decide +kernel

theorem box27686_29_gram1103_run : box27686_29_gram1102_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1102_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1102_left

def box27686_29_gram1103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1102_left 0 0 1 10 (119328273203173) false).map Grid.toRows)
def box27686_29_gram1103_left : Option (Grid 12) := box27686_29_gram1103_leftRows.map Grid.ofRows
theorem box27686_29_gram1103_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1102_left 0 0 1 10 (119328273203173) false = box27686_29_gram1103_left := by decide +kernel

def box27686_29_gram1103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1102_left 0 0 1 10 (119328273203173) true).map Grid.toRows)
def box27686_29_gram1103_right : Option (Grid 12) := box27686_29_gram1103_rightRows.map Grid.ofRows
theorem box27686_29_gram1103_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1102_left 0 0 1 10 (119328273203173) true = box27686_29_gram1103_right := by decide +kernel

theorem box27686_29_gram1104_run : box27686_29_gram1103_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1103_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1103_left

def box27686_29_gram1104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1103_left 0 0 1 7 (-117573095669196) false).map Grid.toRows)
def box27686_29_gram1104_left : Option (Grid 12) := box27686_29_gram1104_leftRows.map Grid.ofRows
theorem box27686_29_gram1104_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1103_left 0 0 1 7 (-117573095669196) false = box27686_29_gram1104_left := by decide +kernel

def box27686_29_gram1104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1103_left 0 0 1 7 (-117573095669196) true).map Grid.toRows)
def box27686_29_gram1104_right : Option (Grid 12) := box27686_29_gram1104_rightRows.map Grid.ofRows
theorem box27686_29_gram1104_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1103_left 0 0 1 7 (-117573095669196) true = box27686_29_gram1104_right := by decide +kernel

theorem box27686_29_gram1140_run : box27686_29_gram1104_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1104_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1104_right

def box27686_29_gram1140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1104_right 0 0 3 7 (68368531466384) false).map Grid.toRows)
def box27686_29_gram1140_left : Option (Grid 12) := box27686_29_gram1140_leftRows.map Grid.ofRows
theorem box27686_29_gram1140_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1104_right 0 0 3 7 (68368531466384) false = box27686_29_gram1140_left := by decide +kernel

def box27686_29_gram1140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1104_right 0 0 3 7 (68368531466384) true).map Grid.toRows)
def box27686_29_gram1140_right : Option (Grid 12) := box27686_29_gram1140_rightRows.map Grid.ofRows
theorem box27686_29_gram1140_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1104_right 0 0 3 7 (68368531466384) true = box27686_29_gram1140_right := by decide +kernel

theorem box27686_29_gram1141_run : box27686_29_gram1140_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1140_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1140_left

def box27686_29_gram1141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1140_left 0 0 1 10 (74327698933506) false).map Grid.toRows)
def box27686_29_gram1141_left : Option (Grid 12) := box27686_29_gram1141_leftRows.map Grid.ofRows
theorem box27686_29_gram1141_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1140_left 0 0 1 10 (74327698933506) false = box27686_29_gram1141_left := by decide +kernel

def box27686_29_gram1141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1140_left 0 0 1 10 (74327698933506) true).map Grid.toRows)
def box27686_29_gram1141_right : Option (Grid 12) := box27686_29_gram1141_rightRows.map Grid.ofRows
theorem box27686_29_gram1141_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1140_left 0 0 1 10 (74327698933506) true = box27686_29_gram1141_right := by decide +kernel

theorem box27686_29_gram1142_run : box27686_29_gram1141_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1141_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1141_left

def box27686_29_gram1142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1141_left 0 0 1 7 (-73450110166518) false).map Grid.toRows)
def box27686_29_gram1142_left : Option (Grid 12) := box27686_29_gram1142_leftRows.map Grid.ofRows
theorem box27686_29_gram1142_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1141_left 0 0 1 7 (-73450110166518) false = box27686_29_gram1142_left := by decide +kernel

def box27686_29_gram1142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1141_left 0 0 1 7 (-73450110166518) true).map Grid.toRows)
def box27686_29_gram1142_right : Option (Grid 12) := box27686_29_gram1142_rightRows.map Grid.ofRows
theorem box27686_29_gram1142_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1141_left 0 0 1 7 (-73450110166518) true = box27686_29_gram1142_right := by decide +kernel

theorem box27686_29_gram1180_run : box27686_29_gram1142_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1142_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1142_right

def box27686_29_gram1180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1142_right 0 0 3 7 (44875049753697) false).map Grid.toRows)
def box27686_29_gram1180_left : Option (Grid 12) := box27686_29_gram1180_leftRows.map Grid.ofRows
theorem box27686_29_gram1180_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1142_right 0 0 3 7 (44875049753697) false = box27686_29_gram1180_left := by decide +kernel

def box27686_29_gram1180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1142_right 0 0 3 7 (44875049753697) true).map Grid.toRows)
def box27686_29_gram1180_right : Option (Grid 12) := box27686_29_gram1180_rightRows.map Grid.ofRows
theorem box27686_29_gram1180_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1142_right 0 0 3 7 (44875049753697) true = box27686_29_gram1180_right := by decide +kernel

theorem box27686_29_gram1181_run : box27686_29_gram1180_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1180_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1180_left

def box27686_29_gram1181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1180_left 0 0 1 10 (51827411798673) false).map Grid.toRows)
def box27686_29_gram1181_left : Option (Grid 12) := box27686_29_gram1181_leftRows.map Grid.ofRows
theorem box27686_29_gram1181_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1180_left 0 0 1 10 (51827411798673) false = box27686_29_gram1181_left := by decide +kernel

def box27686_29_gram1181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1180_left 0 0 1 10 (51827411798673) true).map Grid.toRows)
def box27686_29_gram1181_right : Option (Grid 12) := box27686_29_gram1181_rightRows.map Grid.ofRows
theorem box27686_29_gram1181_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1180_left 0 0 1 10 (51827411798673) true = box27686_29_gram1181_right := by decide +kernel

theorem box27686_29_gram1210_run : box27686_29_gram1180_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1180_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1180_right

def box27686_29_gram1210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1180_right 0 0 1 10 (51827411798673) false).map Grid.toRows)
def box27686_29_gram1210_left : Option (Grid 12) := box27686_29_gram1210_leftRows.map Grid.ofRows
theorem box27686_29_gram1210_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1180_right 0 0 1 10 (51827411798673) false = box27686_29_gram1210_left := by decide +kernel

def box27686_29_gram1210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1180_right 0 0 1 10 (51827411798673) true).map Grid.toRows)
def box27686_29_gram1210_right : Option (Grid 12) := box27686_29_gram1210_rightRows.map Grid.ofRows
theorem box27686_29_gram1210_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1180_right 0 0 1 10 (51827411798673) true = box27686_29_gram1210_right := by decide +kernel

theorem box27686_29_gram1230_run : box27686_29_gram1210_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1210_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1210_right

def box27686_29_gram1230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1210_right 0 0 1 7 (-51388617415179) false).map Grid.toRows)
def box27686_29_gram1230_left : Option (Grid 12) := box27686_29_gram1230_leftRows.map Grid.ofRows
theorem box27686_29_gram1230_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1210_right 0 0 1 7 (-51388617415179) false = box27686_29_gram1230_left := by decide +kernel

def box27686_29_gram1230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1210_right 0 0 1 7 (-51388617415179) true).map Grid.toRows)
def box27686_29_gram1230_right : Option (Grid 12) := box27686_29_gram1230_rightRows.map Grid.ofRows
theorem box27686_29_gram1230_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1210_right 0 0 1 7 (-51388617415179) true = box27686_29_gram1230_right := by decide +kernel

theorem box27686_29_gram1232_run : box27686_29_gram1230_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1230_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1230_right

def box27686_29_gram1232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1230_right 0 0 3 7 (56621790610040) false).map Grid.toRows)
def box27686_29_gram1232_left : Option (Grid 12) := box27686_29_gram1232_leftRows.map Grid.ofRows
theorem box27686_29_gram1232_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1230_right 0 0 3 7 (56621790610040) false = box27686_29_gram1232_left := by decide +kernel

def box27686_29_gram1232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1230_right 0 0 3 7 (56621790610040) true).map Grid.toRows)
def box27686_29_gram1232_right : Option (Grid 12) := box27686_29_gram1232_rightRows.map Grid.ofRows
theorem box27686_29_gram1232_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1230_right 0 0 3 7 (56621790610040) true = box27686_29_gram1232_right := by decide +kernel

theorem box27686_29_gram1251_run : box27686_29_gram1141_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1141_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1141_right

def box27686_29_gram1251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1141_right 0 0 1 7 (-73450110166518) false).map Grid.toRows)
def box27686_29_gram1251_left : Option (Grid 12) := box27686_29_gram1251_leftRows.map Grid.ofRows
theorem box27686_29_gram1251_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1141_right 0 0 1 7 (-73450110166518) false = box27686_29_gram1251_left := by decide +kernel

def box27686_29_gram1251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1141_right 0 0 1 7 (-73450110166518) true).map Grid.toRows)
def box27686_29_gram1251_right : Option (Grid 12) := box27686_29_gram1251_rightRows.map Grid.ofRows
theorem box27686_29_gram1251_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1141_right 0 0 1 7 (-73450110166518) true = box27686_29_gram1251_right := by decide +kernel

theorem box27686_29_gram1252_run : box27686_29_gram1251_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1251_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1251_left

def box27686_29_gram1252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1251_left 0 0 3 7 (44875049753697) false).map Grid.toRows)
def box27686_29_gram1252_left : Option (Grid 12) := box27686_29_gram1252_leftRows.map Grid.ofRows
theorem box27686_29_gram1252_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1251_left 0 0 3 7 (44875049753697) false = box27686_29_gram1252_left := by decide +kernel

def box27686_29_gram1252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1251_left 0 0 3 7 (44875049753697) true).map Grid.toRows)
def box27686_29_gram1252_right : Option (Grid 12) := box27686_29_gram1252_rightRows.map Grid.ofRows
theorem box27686_29_gram1252_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1251_left 0 0 3 7 (44875049753697) true = box27686_29_gram1252_right := by decide +kernel

theorem box27686_29_gram1307_run : box27686_29_gram1251_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1251_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1251_right

def box27686_29_gram1307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1251_right 0 0 3 7 (44875049753697) false).map Grid.toRows)
def box27686_29_gram1307_left : Option (Grid 12) := box27686_29_gram1307_leftRows.map Grid.ofRows
theorem box27686_29_gram1307_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1251_right 0 0 3 7 (44875049753697) false = box27686_29_gram1307_left := by decide +kernel

def box27686_29_gram1307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1251_right 0 0 3 7 (44875049753697) true).map Grid.toRows)
def box27686_29_gram1307_right : Option (Grid 12) := box27686_29_gram1307_rightRows.map Grid.ofRows
theorem box27686_29_gram1307_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1251_right 0 0 3 7 (44875049753697) true = box27686_29_gram1307_right := by decide +kernel

theorem box27686_29_gram1308_run : box27686_29_gram1307_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1307_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1307_left

def box27686_29_gram1308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1307_left 0 0 1 10 (96827986068339) false).map Grid.toRows)
def box27686_29_gram1308_left : Option (Grid 12) := box27686_29_gram1308_leftRows.map Grid.ofRows
theorem box27686_29_gram1308_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1307_left 0 0 1 10 (96827986068339) false = box27686_29_gram1308_left := by decide +kernel

def box27686_29_gram1308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1307_left 0 0 1 10 (96827986068339) true).map Grid.toRows)
def box27686_29_gram1308_right : Option (Grid 12) := box27686_29_gram1308_rightRows.map Grid.ofRows
theorem box27686_29_gram1308_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1307_left 0 0 1 10 (96827986068339) true = box27686_29_gram1308_right := by decide +kernel

theorem box27686_29_gram1309_run : box27686_29_gram1308_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1308_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1308_left

def box27686_29_gram1309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1308_left 0 0 1 7 (-51388617415179) false).map Grid.toRows)
def box27686_29_gram1309_left : Option (Grid 12) := box27686_29_gram1309_leftRows.map Grid.ofRows
theorem box27686_29_gram1309_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1308_left 0 0 1 7 (-51388617415179) false = box27686_29_gram1309_left := by decide +kernel

def box27686_29_gram1309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1308_left 0 0 1 7 (-51388617415179) true).map Grid.toRows)
def box27686_29_gram1309_right : Option (Grid 12) := box27686_29_gram1309_rightRows.map Grid.ofRows
theorem box27686_29_gram1309_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1308_left 0 0 1 7 (-51388617415179) true = box27686_29_gram1309_right := by decide +kernel

theorem box27686_29_gram1336_run : box27686_29_gram1308_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1308_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1308_right

def box27686_29_gram1336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1308_right 0 0 1 7 (-51388617415179) false).map Grid.toRows)
def box27686_29_gram1336_left : Option (Grid 12) := box27686_29_gram1336_leftRows.map Grid.ofRows
theorem box27686_29_gram1336_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1308_right 0 0 1 7 (-51388617415179) false = box27686_29_gram1336_left := by decide +kernel

def box27686_29_gram1336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1308_right 0 0 1 7 (-51388617415179) true).map Grid.toRows)
def box27686_29_gram1336_right : Option (Grid 12) := box27686_29_gram1336_rightRows.map Grid.ofRows
theorem box27686_29_gram1336_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1308_right 0 0 1 7 (-51388617415179) true = box27686_29_gram1336_right := by decide +kernel

def box27686_29_gram1337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1336_left.bind (run row27686Orientation.signs 6 0x954143a754a1a471a3717031))).map Grid.toRows)
def box27686_29_gram1337_run0 : Option (Grid 12) := box27686_29_gram1337_run0Rows.map Grid.ofRows
theorem box27686_29_gram1337_run0_eq : (box27686_29_gram1336_left.bind (run row27686Orientation.signs 6 0x954143a754a1a471a3717031)) = box27686_29_gram1337_run0 := by decide +kernel

theorem box27686_29_gram1337_run : box27686_29_gram1336_left.bind (run row27686Orientation.signs 6 0x954143a754a1a471a3717031) = box27686_29_gram1337_run0 :=
  box27686_29_gram1337_run0_eq

def box27686_29_gram1337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1337_run0 0 0 3 7 (33128308897353) false).map Grid.toRows)
def box27686_29_gram1337_left : Option (Grid 12) := box27686_29_gram1337_leftRows.map Grid.ofRows
theorem box27686_29_gram1337_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1337_run0 0 0 3 7 (33128308897353) false = box27686_29_gram1337_left := by decide +kernel

def box27686_29_gram1337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1337_run0 0 0 3 7 (33128308897353) true).map Grid.toRows)
def box27686_29_gram1337_right : Option (Grid 12) := box27686_29_gram1337_rightRows.map Grid.ofRows
theorem box27686_29_gram1337_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1337_run0 0 0 3 7 (33128308897353) true = box27686_29_gram1337_right := by decide +kernel

def box27686_29_gram1362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1336_right.bind (run row27686Orientation.signs 12 0x217332102130321021733210217332102130321021303210))).map Grid.toRows)
def box27686_29_gram1362_run0 : Option (Grid 12) := box27686_29_gram1362_run0Rows.map Grid.ofRows
theorem box27686_29_gram1362_run0_eq : (box27686_29_gram1336_right.bind (run row27686Orientation.signs 12 0x217332102130321021733210217332102130321021303210)) = box27686_29_gram1362_run0 := by decide +kernel

theorem box27686_29_gram1362_run : box27686_29_gram1336_right.bind (run row27686Orientation.signs 12 0x217332102130321021733210217332102130321021303210) = box27686_29_gram1362_run0 :=
  box27686_29_gram1362_run0_eq

def box27686_29_gram1362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1362_run0 0 0 3 7 (33128308897353) false).map Grid.toRows)
def box27686_29_gram1362_left : Option (Grid 12) := box27686_29_gram1362_leftRows.map Grid.ofRows
theorem box27686_29_gram1362_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1362_run0 0 0 3 7 (33128308897353) false = box27686_29_gram1362_left := by decide +kernel

def box27686_29_gram1362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1362_run0 0 0 3 7 (33128308897353) true).map Grid.toRows)
def box27686_29_gram1362_right : Option (Grid 12) := box27686_29_gram1362_rightRows.map Grid.ofRows
theorem box27686_29_gram1362_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1362_run0 0 0 3 7 (33128308897353) true = box27686_29_gram1362_right := by decide +kernel

theorem box27686_29_gram1383_run : box27686_29_gram1307_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1307_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1307_right

def box27686_29_gram1383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1307_right 0 0 1 10 (96827986068339) false).map Grid.toRows)
def box27686_29_gram1383_left : Option (Grid 12) := box27686_29_gram1383_leftRows.map Grid.ofRows
theorem box27686_29_gram1383_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1307_right 0 0 1 10 (96827986068339) false = box27686_29_gram1383_left := by decide +kernel

def box27686_29_gram1383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1307_right 0 0 1 10 (96827986068339) true).map Grid.toRows)
def box27686_29_gram1383_right : Option (Grid 12) := box27686_29_gram1383_rightRows.map Grid.ofRows
theorem box27686_29_gram1383_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1307_right 0 0 1 10 (96827986068339) true = box27686_29_gram1383_right := by decide +kernel

theorem box27686_29_gram1384_run : box27686_29_gram1383_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1383_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1383_left

def box27686_29_gram1384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1383_left 0 0 1 7 (-51388617415179) false).map Grid.toRows)
def box27686_29_gram1384_left : Option (Grid 12) := box27686_29_gram1384_leftRows.map Grid.ofRows
theorem box27686_29_gram1384_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1383_left 0 0 1 7 (-51388617415179) false = box27686_29_gram1384_left := by decide +kernel

def box27686_29_gram1384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1383_left 0 0 1 7 (-51388617415179) true).map Grid.toRows)
def box27686_29_gram1384_right : Option (Grid 12) := box27686_29_gram1384_rightRows.map Grid.ofRows
theorem box27686_29_gram1384_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1383_left 0 0 1 7 (-51388617415179) true = box27686_29_gram1384_right := by decide +kernel

theorem box27686_29_gram1394_run : box27686_29_gram1384_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1384_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1384_right

def box27686_29_gram1394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1384_right 0 0 3 7 (56621790610040) false).map Grid.toRows)
def box27686_29_gram1394_left : Option (Grid 12) := box27686_29_gram1394_leftRows.map Grid.ofRows
theorem box27686_29_gram1394_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1384_right 0 0 3 7 (56621790610040) false = box27686_29_gram1394_left := by decide +kernel

def box27686_29_gram1394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1384_right 0 0 3 7 (56621790610040) true).map Grid.toRows)
def box27686_29_gram1394_right : Option (Grid 12) := box27686_29_gram1394_rightRows.map Grid.ofRows
theorem box27686_29_gram1394_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1384_right 0 0 3 7 (56621790610040) true = box27686_29_gram1394_right := by decide +kernel

theorem box27686_29_gram1406_run : box27686_29_gram1394_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1394_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1394_right

def box27686_29_gram1406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1394_right 0 0 1 10 (85577842500922) false).map Grid.toRows)
def box27686_29_gram1406_left : Option (Grid 12) := box27686_29_gram1406_leftRows.map Grid.ofRows
theorem box27686_29_gram1406_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1394_right 0 0 1 10 (85577842500922) false = box27686_29_gram1406_left := by decide +kernel

def box27686_29_gram1406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1394_right 0 0 1 10 (85577842500922) true).map Grid.toRows)
def box27686_29_gram1406_right : Option (Grid 12) := box27686_29_gram1406_rightRows.map Grid.ofRows
theorem box27686_29_gram1406_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1394_right 0 0 1 10 (85577842500922) true = box27686_29_gram1406_right := by decide +kernel

theorem box27686_29_gram1423_run : box27686_29_gram1383_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1383_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1383_right

def box27686_29_gram1423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1383_right 0 0 1 7 (-51388617415179) false).map Grid.toRows)
def box27686_29_gram1423_left : Option (Grid 12) := box27686_29_gram1423_leftRows.map Grid.ofRows
theorem box27686_29_gram1423_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1383_right 0 0 1 7 (-51388617415179) false = box27686_29_gram1423_left := by decide +kernel

def box27686_29_gram1423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1383_right 0 0 1 7 (-51388617415179) true).map Grid.toRows)
def box27686_29_gram1423_right : Option (Grid 12) := box27686_29_gram1423_rightRows.map Grid.ofRows
theorem box27686_29_gram1423_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1383_right 0 0 1 7 (-51388617415179) true = box27686_29_gram1423_right := by decide +kernel

def box27686_29_gram1424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1423_left.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
def box27686_29_gram1424_run0 : Option (Grid 12) := box27686_29_gram1424_run0Rows.map Grid.ofRows
theorem box27686_29_gram1424_run0_eq : (box27686_29_gram1423_left.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_29_gram1424_run0 := by decide +kernel

theorem box27686_29_gram1424_run : box27686_29_gram1423_left.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_29_gram1424_run0 :=
  box27686_29_gram1424_run0_eq

def box27686_29_gram1424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1424_run0 0 0 3 7 (56621790610040) false).map Grid.toRows)
def box27686_29_gram1424_left : Option (Grid 12) := box27686_29_gram1424_leftRows.map Grid.ofRows
theorem box27686_29_gram1424_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1424_run0 0 0 3 7 (56621790610040) false = box27686_29_gram1424_left := by decide +kernel

def box27686_29_gram1424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1424_run0 0 0 3 7 (56621790610040) true).map Grid.toRows)
def box27686_29_gram1424_right : Option (Grid 12) := box27686_29_gram1424_rightRows.map Grid.ofRows
theorem box27686_29_gram1424_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1424_run0 0 0 3 7 (56621790610040) true = box27686_29_gram1424_right := by decide +kernel

theorem box27686_29_gram1449_run : box27686_29_gram1423_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1423_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1423_right

def box27686_29_gram1449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1423_right 0 0 3 7 (56621790610040) false).map Grid.toRows)
def box27686_29_gram1449_left : Option (Grid 12) := box27686_29_gram1449_leftRows.map Grid.ofRows
theorem box27686_29_gram1449_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1423_right 0 0 3 7 (56621790610040) false = box27686_29_gram1449_left := by decide +kernel

def box27686_29_gram1449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1423_right 0 0 3 7 (56621790610040) true).map Grid.toRows)
def box27686_29_gram1449_right : Option (Grid 12) := box27686_29_gram1449_rightRows.map Grid.ofRows
theorem box27686_29_gram1449_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1423_right 0 0 3 7 (56621790610040) true = box27686_29_gram1449_right := by decide +kernel

def box27686_29_gram1450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1449_left.bind (run row27686Orientation.signs 14 0x21732130321021732130321021732130321021303210213087a3a371))).map Grid.toRows)
def box27686_29_gram1450_run0 : Option (Grid 12) := box27686_29_gram1450_run0Rows.map Grid.ofRows
theorem box27686_29_gram1450_run0_eq : (box27686_29_gram1449_left.bind (run row27686Orientation.signs 14 0x21732130321021732130321021732130321021303210213087a3a371)) = box27686_29_gram1450_run0 := by decide +kernel

theorem box27686_29_gram1450_run : box27686_29_gram1449_left.bind (run row27686Orientation.signs 14 0x21732130321021732130321021732130321021303210213087a3a371) = box27686_29_gram1450_run0 :=
  box27686_29_gram1450_run0_eq

def box27686_29_gram1450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1450_run0 0 0 1 10 (108078129635756) false).map Grid.toRows)
def box27686_29_gram1450_left : Option (Grid 12) := box27686_29_gram1450_leftRows.map Grid.ofRows
theorem box27686_29_gram1450_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1450_run0 0 0 1 10 (108078129635756) false = box27686_29_gram1450_left := by decide +kernel

def box27686_29_gram1450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1450_run0 0 0 1 10 (108078129635756) true).map Grid.toRows)
def box27686_29_gram1450_right : Option (Grid 12) := box27686_29_gram1450_rightRows.map Grid.ofRows
theorem box27686_29_gram1450_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1450_run0 0 0 1 10 (108078129635756) true = box27686_29_gram1450_right := by decide +kernel

def box27686_29_gram1467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1449_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031))).map Grid.toRows)
def box27686_29_gram1467_run0 : Option (Grid 12) := box27686_29_gram1467_run0Rows.map Grid.ofRows
theorem box27686_29_gram1467_run0_eq : (box27686_29_gram1449_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031)) = box27686_29_gram1467_run0 := by decide +kernel

theorem box27686_29_gram1467_run : box27686_29_gram1449_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031) = box27686_29_gram1467_run0 :=
  box27686_29_gram1467_run0_eq

def box27686_29_gram1467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1467_run0 0 0 1 10 (108078129635756) false).map Grid.toRows)
def box27686_29_gram1467_left : Option (Grid 12) := box27686_29_gram1467_leftRows.map Grid.ofRows
theorem box27686_29_gram1467_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1467_run0 0 0 1 10 (108078129635756) false = box27686_29_gram1467_left := by decide +kernel

def box27686_29_gram1467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1467_run0 0 0 1 10 (108078129635756) true).map Grid.toRows)
def box27686_29_gram1467_right : Option (Grid 12) := box27686_29_gram1467_rightRows.map Grid.ofRows
theorem box27686_29_gram1467_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1467_run0 0 0 1 10 (108078129635756) true = box27686_29_gram1467_right := by decide +kernel

theorem box27686_29_gram1490_run : box27686_29_gram1140_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1140_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1140_right

def box27686_29_gram1490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1140_right 0 0 1 10 (74327698933506) false).map Grid.toRows)
def box27686_29_gram1490_left : Option (Grid 12) := box27686_29_gram1490_leftRows.map Grid.ofRows
theorem box27686_29_gram1490_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1140_right 0 0 1 10 (74327698933506) false = box27686_29_gram1490_left := by decide +kernel

def box27686_29_gram1490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1140_right 0 0 1 10 (74327698933506) true).map Grid.toRows)
def box27686_29_gram1490_right : Option (Grid 12) := box27686_29_gram1490_rightRows.map Grid.ofRows
theorem box27686_29_gram1490_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1140_right 0 0 1 10 (74327698933506) true = box27686_29_gram1490_right := by decide +kernel

theorem box27686_29_gram1491_run : box27686_29_gram1490_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1490_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1490_left

def box27686_29_gram1491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1490_left 0 0 1 7 (-73450110166518) false).map Grid.toRows)
def box27686_29_gram1491_left : Option (Grid 12) := box27686_29_gram1491_leftRows.map Grid.ofRows
theorem box27686_29_gram1491_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1490_left 0 0 1 7 (-73450110166518) false = box27686_29_gram1491_left := by decide +kernel

def box27686_29_gram1491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1490_left 0 0 1 7 (-73450110166518) true).map Grid.toRows)
def box27686_29_gram1491_right : Option (Grid 12) := box27686_29_gram1491_rightRows.map Grid.ofRows
theorem box27686_29_gram1491_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1490_left 0 0 1 7 (-73450110166518) true = box27686_29_gram1491_right := by decide +kernel

theorem box27686_29_gram1507_run : box27686_29_gram1491_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1491_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1491_right

def box27686_29_gram1507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1491_right 0 0 3 7 (91862013179071) false).map Grid.toRows)
def box27686_29_gram1507_left : Option (Grid 12) := box27686_29_gram1507_leftRows.map Grid.ofRows
theorem box27686_29_gram1507_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1491_right 0 0 3 7 (91862013179071) false = box27686_29_gram1507_left := by decide +kernel

def box27686_29_gram1507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1491_right 0 0 3 7 (91862013179071) true).map Grid.toRows)
def box27686_29_gram1507_right : Option (Grid 12) := box27686_29_gram1507_rightRows.map Grid.ofRows
theorem box27686_29_gram1507_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1491_right 0 0 3 7 (91862013179071) true = box27686_29_gram1507_right := by decide +kernel

def box27686_29_gram1508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1507_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_29_gram1508_run0 : Option (Grid 12) := box27686_29_gram1508_run0Rows.map Grid.ofRows
theorem box27686_29_gram1508_run0_eq : (box27686_29_gram1507_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_29_gram1508_run0 := by decide +kernel

theorem box27686_29_gram1508_run : box27686_29_gram1507_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_29_gram1508_run0 :=
  box27686_29_gram1508_run0_eq

def box27686_29_gram1508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1508_run0 0 0 1 10 (51827411798673) false).map Grid.toRows)
def box27686_29_gram1508_left : Option (Grid 12) := box27686_29_gram1508_leftRows.map Grid.ofRows
theorem box27686_29_gram1508_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1508_run0 0 0 1 10 (51827411798673) false = box27686_29_gram1508_left := by decide +kernel

def box27686_29_gram1508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1508_run0 0 0 1 10 (51827411798673) true).map Grid.toRows)
def box27686_29_gram1508_right : Option (Grid 12) := box27686_29_gram1508_rightRows.map Grid.ofRows
theorem box27686_29_gram1508_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1508_run0 0 0 1 10 (51827411798673) true = box27686_29_gram1508_right := by decide +kernel

theorem box27686_29_gram1534_run : box27686_29_gram1508_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1508_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1508_right

def box27686_29_gram1534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1508_right 0 0 1 7 (-51388617415179) false).map Grid.toRows)
def box27686_29_gram1534_left : Option (Grid 12) := box27686_29_gram1534_leftRows.map Grid.ofRows
theorem box27686_29_gram1534_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1508_right 0 0 1 7 (-51388617415179) false = box27686_29_gram1534_left := by decide +kernel

def box27686_29_gram1534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1508_right 0 0 1 7 (-51388617415179) true).map Grid.toRows)
def box27686_29_gram1534_right : Option (Grid 12) := box27686_29_gram1534_rightRows.map Grid.ofRows
theorem box27686_29_gram1534_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1508_right 0 0 1 7 (-51388617415179) true = box27686_29_gram1534_right := by decide +kernel

theorem box27686_29_gram1536_run : box27686_29_gram1534_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1534_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1534_right

def box27686_29_gram1536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1534_right 0 0 3 7 (80115272322727) false).map Grid.toRows)
def box27686_29_gram1536_left : Option (Grid 12) := box27686_29_gram1536_leftRows.map Grid.ofRows
theorem box27686_29_gram1536_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1534_right 0 0 3 7 (80115272322727) false = box27686_29_gram1536_left := by decide +kernel

def box27686_29_gram1536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1534_right 0 0 3 7 (80115272322727) true).map Grid.toRows)
def box27686_29_gram1536_right : Option (Grid 12) := box27686_29_gram1536_rightRows.map Grid.ofRows
theorem box27686_29_gram1536_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1534_right 0 0 3 7 (80115272322727) true = box27686_29_gram1536_right := by decide +kernel

def box27686_29_gram1537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1536_left.bind (run row27686Orientation.signs 4 0x9230637232707031))).map Grid.toRows)
def box27686_29_gram1537_run0 : Option (Grid 12) := box27686_29_gram1537_run0Rows.map Grid.ofRows
theorem box27686_29_gram1537_run0_eq : (box27686_29_gram1536_left.bind (run row27686Orientation.signs 4 0x9230637232707031)) = box27686_29_gram1537_run0 := by decide +kernel

theorem box27686_29_gram1537_run : box27686_29_gram1536_left.bind (run row27686Orientation.signs 4 0x9230637232707031) = box27686_29_gram1537_run0 :=
  box27686_29_gram1537_run0_eq

def box27686_29_gram1537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1537_run0 0 0 1 10 (63077555366089) false).map Grid.toRows)
def box27686_29_gram1537_left : Option (Grid 12) := box27686_29_gram1537_leftRows.map Grid.ofRows
theorem box27686_29_gram1537_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1537_run0 0 0 1 10 (63077555366089) false = box27686_29_gram1537_left := by decide +kernel

def box27686_29_gram1537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1537_run0 0 0 1 10 (63077555366089) true).map Grid.toRows)
def box27686_29_gram1537_right : Option (Grid 12) := box27686_29_gram1537_rightRows.map Grid.ofRows
theorem box27686_29_gram1537_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1537_run0 0 0 1 10 (63077555366089) true = box27686_29_gram1537_right := by decide +kernel

def box27686_29_gram1554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1536_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_29_gram1554_run0 : Option (Grid 12) := box27686_29_gram1554_run0Rows.map Grid.ofRows
theorem box27686_29_gram1554_run0_eq : (box27686_29_gram1536_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_29_gram1554_run0 := by decide +kernel

theorem box27686_29_gram1554_run : box27686_29_gram1536_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_29_gram1554_run0 :=
  box27686_29_gram1554_run0_eq

def box27686_29_gram1554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1554_run0 0 0 1 10 (63077555366089) false).map Grid.toRows)
def box27686_29_gram1554_left : Option (Grid 12) := box27686_29_gram1554_leftRows.map Grid.ofRows
theorem box27686_29_gram1554_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1554_run0 0 0 1 10 (63077555366089) false = box27686_29_gram1554_left := by decide +kernel

def box27686_29_gram1554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1554_run0 0 0 1 10 (63077555366089) true).map Grid.toRows)
def box27686_29_gram1554_right : Option (Grid 12) := box27686_29_gram1554_rightRows.map Grid.ofRows
theorem box27686_29_gram1554_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1554_run0 0 0 1 10 (63077555366089) true = box27686_29_gram1554_right := by decide +kernel

def box27686_29_gram1581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1507_right.bind (run row27686Orientation.signs 2 0x84314371))).map Grid.toRows)
def box27686_29_gram1581_run0 : Option (Grid 12) := box27686_29_gram1581_run0Rows.map Grid.ofRows
theorem box27686_29_gram1581_run0_eq : (box27686_29_gram1507_right.bind (run row27686Orientation.signs 2 0x84314371)) = box27686_29_gram1581_run0 := by decide +kernel

theorem box27686_29_gram1581_run : box27686_29_gram1507_right.bind (run row27686Orientation.signs 2 0x84314371) = box27686_29_gram1581_run0 :=
  box27686_29_gram1581_run0_eq

def box27686_29_gram1581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1581_run0 0 0 1 10 (51827411798673) false).map Grid.toRows)
def box27686_29_gram1581_left : Option (Grid 12) := box27686_29_gram1581_leftRows.map Grid.ofRows
theorem box27686_29_gram1581_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1581_run0 0 0 1 10 (51827411798673) false = box27686_29_gram1581_left := by decide +kernel

def box27686_29_gram1581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1581_run0 0 0 1 10 (51827411798673) true).map Grid.toRows)
def box27686_29_gram1581_right : Option (Grid 12) := box27686_29_gram1581_rightRows.map Grid.ofRows
theorem box27686_29_gram1581_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1581_run0 0 0 1 10 (51827411798673) true = box27686_29_gram1581_right := by decide +kernel

theorem box27686_29_gram1599_run : box27686_29_gram1581_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1581_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1581_right

def box27686_29_gram1599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1581_right 0 0 1 7 (-51388617415179) false).map Grid.toRows)
def box27686_29_gram1599_left : Option (Grid 12) := box27686_29_gram1599_leftRows.map Grid.ofRows
theorem box27686_29_gram1599_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1581_right 0 0 1 7 (-51388617415179) false = box27686_29_gram1599_left := by decide +kernel

def box27686_29_gram1599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1581_right 0 0 1 7 (-51388617415179) true).map Grid.toRows)
def box27686_29_gram1599_right : Option (Grid 12) := box27686_29_gram1599_rightRows.map Grid.ofRows
theorem box27686_29_gram1599_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1581_right 0 0 1 7 (-51388617415179) true = box27686_29_gram1599_right := by decide +kernel

theorem box27686_29_gram1601_run : box27686_29_gram1599_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1599_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1599_right

def box27686_29_gram1601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1599_right 0 0 3 7 (103608754035414) false).map Grid.toRows)
def box27686_29_gram1601_left : Option (Grid 12) := box27686_29_gram1601_leftRows.map Grid.ofRows
theorem box27686_29_gram1601_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1599_right 0 0 3 7 (103608754035414) false = box27686_29_gram1601_left := by decide +kernel

def box27686_29_gram1601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1599_right 0 0 3 7 (103608754035414) true).map Grid.toRows)
def box27686_29_gram1601_right : Option (Grid 12) := box27686_29_gram1601_rightRows.map Grid.ofRows
theorem box27686_29_gram1601_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1599_right 0 0 3 7 (103608754035414) true = box27686_29_gram1601_right := by decide +kernel

def box27686_29_gram1602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1601_left.bind (run row27686Orientation.signs 7 0x917397839830807387a192747031))).map Grid.toRows)
def box27686_29_gram1602_run0 : Option (Grid 12) := box27686_29_gram1602_run0Rows.map Grid.ofRows
theorem box27686_29_gram1602_run0_eq : (box27686_29_gram1601_left.bind (run row27686Orientation.signs 7 0x917397839830807387a192747031)) = box27686_29_gram1602_run0 := by decide +kernel

theorem box27686_29_gram1602_run : box27686_29_gram1601_left.bind (run row27686Orientation.signs 7 0x917397839830807387a192747031) = box27686_29_gram1602_run0 :=
  box27686_29_gram1602_run0_eq

def box27686_29_gram1602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1602_run0 0 0 1 10 (63077555366089) false).map Grid.toRows)
def box27686_29_gram1602_left : Option (Grid 12) := box27686_29_gram1602_leftRows.map Grid.ofRows
theorem box27686_29_gram1602_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1602_run0 0 0 1 10 (63077555366089) false = box27686_29_gram1602_left := by decide +kernel

def box27686_29_gram1602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1602_run0 0 0 1 10 (63077555366089) true).map Grid.toRows)
def box27686_29_gram1602_right : Option (Grid 12) := box27686_29_gram1602_rightRows.map Grid.ofRows
theorem box27686_29_gram1602_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1602_run0 0 0 1 10 (63077555366089) true = box27686_29_gram1602_right := by decide +kernel

theorem box27686_29_gram1646_run : box27686_29_gram1490_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1490_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1490_right

def box27686_29_gram1646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1490_right 0 0 1 7 (-73450110166518) false).map Grid.toRows)
def box27686_29_gram1646_left : Option (Grid 12) := box27686_29_gram1646_leftRows.map Grid.ofRows
theorem box27686_29_gram1646_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1490_right 0 0 1 7 (-73450110166518) false = box27686_29_gram1646_left := by decide +kernel

def box27686_29_gram1646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1490_right 0 0 1 7 (-73450110166518) true).map Grid.toRows)
def box27686_29_gram1646_right : Option (Grid 12) := box27686_29_gram1646_rightRows.map Grid.ofRows
theorem box27686_29_gram1646_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1490_right 0 0 1 7 (-73450110166518) true = box27686_29_gram1646_right := by decide +kernel

theorem box27686_29_gram1690_run : box27686_29_gram1646_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1646_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1646_right

def box27686_29_gram1690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1646_right 0 0 3 7 (91862013179071) false).map Grid.toRows)
def box27686_29_gram1690_left : Option (Grid 12) := box27686_29_gram1690_leftRows.map Grid.ofRows
theorem box27686_29_gram1690_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1646_right 0 0 3 7 (91862013179071) false = box27686_29_gram1690_left := by decide +kernel

def box27686_29_gram1690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1646_right 0 0 3 7 (91862013179071) true).map Grid.toRows)
def box27686_29_gram1690_right : Option (Grid 12) := box27686_29_gram1690_rightRows.map Grid.ofRows
theorem box27686_29_gram1690_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1646_right 0 0 3 7 (91862013179071) true = box27686_29_gram1690_right := by decide +kernel

theorem box27686_29_gram1691_run : box27686_29_gram1690_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1690_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1690_left

def box27686_29_gram1691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1690_left 0 0 1 10 (96827986068339) false).map Grid.toRows)
def box27686_29_gram1691_left : Option (Grid 12) := box27686_29_gram1691_leftRows.map Grid.ofRows
theorem box27686_29_gram1691_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1690_left 0 0 1 10 (96827986068339) false = box27686_29_gram1691_left := by decide +kernel

def box27686_29_gram1691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1690_left 0 0 1 10 (96827986068339) true).map Grid.toRows)
def box27686_29_gram1691_right : Option (Grid 12) := box27686_29_gram1691_rightRows.map Grid.ofRows
theorem box27686_29_gram1691_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1690_left 0 0 1 10 (96827986068339) true = box27686_29_gram1691_right := by decide +kernel

theorem box27686_29_gram1692_run : box27686_29_gram1691_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1691_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1691_left

def box27686_29_gram1692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1691_left 0 0 1 7 (-51388617415179) false).map Grid.toRows)
def box27686_29_gram1692_left : Option (Grid 12) := box27686_29_gram1692_leftRows.map Grid.ofRows
theorem box27686_29_gram1692_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1691_left 0 0 1 7 (-51388617415179) false = box27686_29_gram1692_left := by decide +kernel

def box27686_29_gram1692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1691_left 0 0 1 7 (-51388617415179) true).map Grid.toRows)
def box27686_29_gram1692_right : Option (Grid 12) := box27686_29_gram1692_rightRows.map Grid.ofRows
theorem box27686_29_gram1692_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1691_left 0 0 1 7 (-51388617415179) true = box27686_29_gram1692_right := by decide +kernel

theorem box27686_29_gram1696_run : box27686_29_gram1692_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1692_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1692_right

def box27686_29_gram1696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1692_right 0 0 3 7 (80115272322727) false).map Grid.toRows)
def box27686_29_gram1696_left : Option (Grid 12) := box27686_29_gram1696_leftRows.map Grid.ofRows
theorem box27686_29_gram1696_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1692_right 0 0 3 7 (80115272322727) false = box27686_29_gram1696_left := by decide +kernel

def box27686_29_gram1696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1692_right 0 0 3 7 (80115272322727) true).map Grid.toRows)
def box27686_29_gram1696_right : Option (Grid 12) := box27686_29_gram1696_rightRows.map Grid.ofRows
theorem box27686_29_gram1696_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1692_right 0 0 3 7 (80115272322727) true = box27686_29_gram1696_right := by decide +kernel

def box27686_29_gram1697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1696_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_29_gram1697_run0 : Option (Grid 12) := box27686_29_gram1697_run0Rows.map Grid.ofRows
theorem box27686_29_gram1697_run0_eq : (box27686_29_gram1696_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_29_gram1697_run0 := by decide +kernel

theorem box27686_29_gram1697_run : box27686_29_gram1696_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_29_gram1697_run0 :=
  box27686_29_gram1697_run0_eq

def box27686_29_gram1697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1697_run0 0 0 1 10 (85577842500922) false).map Grid.toRows)
def box27686_29_gram1697_left : Option (Grid 12) := box27686_29_gram1697_leftRows.map Grid.ofRows
theorem box27686_29_gram1697_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1697_run0 0 0 1 10 (85577842500922) false = box27686_29_gram1697_left := by decide +kernel

def box27686_29_gram1697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1697_run0 0 0 1 10 (85577842500922) true).map Grid.toRows)
def box27686_29_gram1697_right : Option (Grid 12) := box27686_29_gram1697_rightRows.map Grid.ofRows
theorem box27686_29_gram1697_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1697_run0 0 0 1 10 (85577842500922) true = box27686_29_gram1697_right := by decide +kernel

def box27686_29_gram1707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1697_right.bind (run row27686Orientation.signs 8 0x84a781738073637287a1817387a1a471))).map Grid.toRows)
def box27686_29_gram1707_run0 : Option (Grid 12) := box27686_29_gram1707_run0Rows.map Grid.ofRows
theorem box27686_29_gram1707_run0_eq : (box27686_29_gram1697_right.bind (run row27686Orientation.signs 8 0x84a781738073637287a1817387a1a471)) = box27686_29_gram1707_run0 := by decide +kernel

theorem box27686_29_gram1707_run : box27686_29_gram1697_right.bind (run row27686Orientation.signs 8 0x84a781738073637287a1817387a1a471) = box27686_29_gram1707_run0 :=
  box27686_29_gram1707_run0_eq

def box27686_29_gram1707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1707_run0 0 0 1 7 (-40357871039510) false).map Grid.toRows)
def box27686_29_gram1707_left : Option (Grid 12) := box27686_29_gram1707_leftRows.map Grid.ofRows
theorem box27686_29_gram1707_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1707_run0 0 0 1 7 (-40357871039510) false = box27686_29_gram1707_left := by decide +kernel

def box27686_29_gram1707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1707_run0 0 0 1 7 (-40357871039510) true).map Grid.toRows)
def box27686_29_gram1707_right : Option (Grid 12) := box27686_29_gram1707_rightRows.map Grid.ofRows
theorem box27686_29_gram1707_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1707_run0 0 0 1 7 (-40357871039510) true = box27686_29_gram1707_right := by decide +kernel

def box27686_29_gram1724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1696_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_29_gram1724_run0 : Option (Grid 12) := box27686_29_gram1724_run0Rows.map Grid.ofRows
theorem box27686_29_gram1724_run0_eq : (box27686_29_gram1696_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_29_gram1724_run0 := by decide +kernel

theorem box27686_29_gram1724_run : box27686_29_gram1696_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_29_gram1724_run0 :=
  box27686_29_gram1724_run0_eq

def box27686_29_gram1724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1724_run0 0 0 1 10 (85577842500922) false).map Grid.toRows)
def box27686_29_gram1724_left : Option (Grid 12) := box27686_29_gram1724_leftRows.map Grid.ofRows
theorem box27686_29_gram1724_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1724_run0 0 0 1 10 (85577842500922) false = box27686_29_gram1724_left := by decide +kernel

def box27686_29_gram1724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1724_run0 0 0 1 10 (85577842500922) true).map Grid.toRows)
def box27686_29_gram1724_right : Option (Grid 12) := box27686_29_gram1724_rightRows.map Grid.ofRows
theorem box27686_29_gram1724_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1724_run0 0 0 1 10 (85577842500922) true = box27686_29_gram1724_right := by decide +kernel

theorem box27686_29_gram1759_run : box27686_29_gram1691_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1691_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1691_right

def box27686_29_gram1759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1691_right 0 0 1 7 (-51388617415179) false).map Grid.toRows)
def box27686_29_gram1759_left : Option (Grid 12) := box27686_29_gram1759_leftRows.map Grid.ofRows
theorem box27686_29_gram1759_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1691_right 0 0 1 7 (-51388617415179) false = box27686_29_gram1759_left := by decide +kernel

def box27686_29_gram1759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1691_right 0 0 1 7 (-51388617415179) true).map Grid.toRows)
def box27686_29_gram1759_right : Option (Grid 12) := box27686_29_gram1759_rightRows.map Grid.ofRows
theorem box27686_29_gram1759_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1691_right 0 0 1 7 (-51388617415179) true = box27686_29_gram1759_right := by decide +kernel

def box27686_29_gram1760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1759_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
def box27686_29_gram1760_run0 : Option (Grid 12) := box27686_29_gram1760_run0Rows.map Grid.ofRows
theorem box27686_29_gram1760_run0_eq : (box27686_29_gram1759_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_29_gram1760_run0 := by decide +kernel

theorem box27686_29_gram1760_run : box27686_29_gram1759_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_29_gram1760_run0 :=
  box27686_29_gram1760_run0_eq

def box27686_29_gram1760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1760_run0 0 0 3 7 (80115272322727) false).map Grid.toRows)
def box27686_29_gram1760_left : Option (Grid 12) := box27686_29_gram1760_leftRows.map Grid.ofRows
theorem box27686_29_gram1760_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1760_run0 0 0 3 7 (80115272322727) false = box27686_29_gram1760_left := by decide +kernel

def box27686_29_gram1760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1760_run0 0 0 3 7 (80115272322727) true).map Grid.toRows)
def box27686_29_gram1760_right : Option (Grid 12) := box27686_29_gram1760_rightRows.map Grid.ofRows
theorem box27686_29_gram1760_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1760_run0 0 0 3 7 (80115272322727) true = box27686_29_gram1760_right := by decide +kernel

theorem box27686_29_gram1791_run : box27686_29_gram1759_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1759_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1759_right

def box27686_29_gram1791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1759_right 0 0 3 7 (80115272322727) false).map Grid.toRows)
def box27686_29_gram1791_left : Option (Grid 12) := box27686_29_gram1791_leftRows.map Grid.ofRows
theorem box27686_29_gram1791_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1759_right 0 0 3 7 (80115272322727) false = box27686_29_gram1791_left := by decide +kernel

def box27686_29_gram1791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1759_right 0 0 3 7 (80115272322727) true).map Grid.toRows)
def box27686_29_gram1791_right : Option (Grid 12) := box27686_29_gram1791_rightRows.map Grid.ofRows
theorem box27686_29_gram1791_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1759_right 0 0 3 7 (80115272322727) true = box27686_29_gram1791_right := by decide +kernel

theorem box27686_29_gram1792_run : box27686_29_gram1791_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1791_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1791_left

def box27686_29_gram1792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1791_left 0 0 1 10 (108078129635756) false).map Grid.toRows)
def box27686_29_gram1792_left : Option (Grid 12) := box27686_29_gram1792_leftRows.map Grid.ofRows
theorem box27686_29_gram1792_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1791_left 0 0 1 10 (108078129635756) false = box27686_29_gram1792_left := by decide +kernel

def box27686_29_gram1792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1791_left 0 0 1 10 (108078129635756) true).map Grid.toRows)
def box27686_29_gram1792_right : Option (Grid 12) := box27686_29_gram1792_rightRows.map Grid.ofRows
theorem box27686_29_gram1792_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1791_left 0 0 1 10 (108078129635756) true = box27686_29_gram1792_right := by decide +kernel

theorem box27686_29_gram1819_run : box27686_29_gram1791_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1791_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1791_right

def box27686_29_gram1819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1791_right 0 0 1 10 (108078129635756) false).map Grid.toRows)
def box27686_29_gram1819_left : Option (Grid 12) := box27686_29_gram1819_leftRows.map Grid.ofRows
theorem box27686_29_gram1819_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1791_right 0 0 1 10 (108078129635756) false = box27686_29_gram1819_left := by decide +kernel

def box27686_29_gram1819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1791_right 0 0 1 10 (108078129635756) true).map Grid.toRows)
def box27686_29_gram1819_right : Option (Grid 12) := box27686_29_gram1819_rightRows.map Grid.ofRows
theorem box27686_29_gram1819_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1791_right 0 0 1 10 (108078129635756) true = box27686_29_gram1819_right := by decide +kernel

theorem box27686_29_gram1850_run : box27686_29_gram1690_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1690_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1690_right

def box27686_29_gram1850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1690_right 0 0 1 10 (96827986068339) false).map Grid.toRows)
def box27686_29_gram1850_left : Option (Grid 12) := box27686_29_gram1850_leftRows.map Grid.ofRows
theorem box27686_29_gram1850_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1690_right 0 0 1 10 (96827986068339) false = box27686_29_gram1850_left := by decide +kernel

def box27686_29_gram1850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1690_right 0 0 1 10 (96827986068339) true).map Grid.toRows)
def box27686_29_gram1850_right : Option (Grid 12) := box27686_29_gram1850_rightRows.map Grid.ofRows
theorem box27686_29_gram1850_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1690_right 0 0 1 10 (96827986068339) true = box27686_29_gram1850_right := by decide +kernel

theorem box27686_29_gram1851_run : box27686_29_gram1850_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1850_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1850_left

def box27686_29_gram1851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1850_left 0 0 1 7 (-51388617415179) false).map Grid.toRows)
def box27686_29_gram1851_left : Option (Grid 12) := box27686_29_gram1851_leftRows.map Grid.ofRows
theorem box27686_29_gram1851_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1850_left 0 0 1 7 (-51388617415179) false = box27686_29_gram1851_left := by decide +kernel

def box27686_29_gram1851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1850_left 0 0 1 7 (-51388617415179) true).map Grid.toRows)
def box27686_29_gram1851_right : Option (Grid 12) := box27686_29_gram1851_rightRows.map Grid.ofRows
theorem box27686_29_gram1851_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1850_left 0 0 1 7 (-51388617415179) true = box27686_29_gram1851_right := by decide +kernel

theorem box27686_29_gram1857_run : box27686_29_gram1851_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1851_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1851_right

def box27686_29_gram1857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1851_right 0 0 3 7 (103608754035414) false).map Grid.toRows)
def box27686_29_gram1857_left : Option (Grid 12) := box27686_29_gram1857_leftRows.map Grid.ofRows
theorem box27686_29_gram1857_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1851_right 0 0 3 7 (103608754035414) false = box27686_29_gram1857_left := by decide +kernel

def box27686_29_gram1857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1851_right 0 0 3 7 (103608754035414) true).map Grid.toRows)
def box27686_29_gram1857_right : Option (Grid 12) := box27686_29_gram1857_rightRows.map Grid.ofRows
theorem box27686_29_gram1857_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1851_right 0 0 3 7 (103608754035414) true = box27686_29_gram1857_right := by decide +kernel

def box27686_29_gram1858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1857_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_29_gram1858_run0 : Option (Grid 12) := box27686_29_gram1858_run0Rows.map Grid.ofRows
theorem box27686_29_gram1858_run0_eq : (box27686_29_gram1857_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_29_gram1858_run0 := by decide +kernel

theorem box27686_29_gram1858_run : box27686_29_gram1857_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_29_gram1858_run0 :=
  box27686_29_gram1858_run0_eq

def box27686_29_gram1858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1858_run0 0 0 1 10 (85577842500922) false).map Grid.toRows)
def box27686_29_gram1858_left : Option (Grid 12) := box27686_29_gram1858_leftRows.map Grid.ofRows
theorem box27686_29_gram1858_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1858_run0 0 0 1 10 (85577842500922) false = box27686_29_gram1858_left := by decide +kernel

def box27686_29_gram1858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1858_run0 0 0 1 10 (85577842500922) true).map Grid.toRows)
def box27686_29_gram1858_right : Option (Grid 12) := box27686_29_gram1858_rightRows.map Grid.ofRows
theorem box27686_29_gram1858_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1858_run0 0 0 1 10 (85577842500922) true = box27686_29_gram1858_right := by decide +kernel

theorem box27686_29_gram1874_run : box27686_29_gram1858_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1858_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1858_right

def box27686_29_gram1874_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1858_right 0 0 1 7 (-40357871039510) false).map Grid.toRows)
def box27686_29_gram1874_left : Option (Grid 12) := box27686_29_gram1874_leftRows.map Grid.ofRows
theorem box27686_29_gram1874_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1858_right 0 0 1 7 (-40357871039510) false = box27686_29_gram1874_left := by decide +kernel

def box27686_29_gram1874_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1858_right 0 0 1 7 (-40357871039510) true).map Grid.toRows)
def box27686_29_gram1874_right : Option (Grid 12) := box27686_29_gram1874_rightRows.map Grid.ofRows
theorem box27686_29_gram1874_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1858_right 0 0 1 7 (-40357871039510) true = box27686_29_gram1874_right := by decide +kernel

def box27686_29_gram1895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1857_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_29_gram1895_run0 : Option (Grid 12) := box27686_29_gram1895_run0Rows.map Grid.ofRows
theorem box27686_29_gram1895_run0_eq : (box27686_29_gram1857_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_29_gram1895_run0 := by decide +kernel

theorem box27686_29_gram1895_run : box27686_29_gram1857_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_29_gram1895_run0 :=
  box27686_29_gram1895_run0_eq

def box27686_29_gram1895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1895_run0 0 0 1 10 (85577842500922) false).map Grid.toRows)
def box27686_29_gram1895_left : Option (Grid 12) := box27686_29_gram1895_leftRows.map Grid.ofRows
theorem box27686_29_gram1895_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1895_run0 0 0 1 10 (85577842500922) false = box27686_29_gram1895_left := by decide +kernel

def box27686_29_gram1895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1895_run0 0 0 1 10 (85577842500922) true).map Grid.toRows)
def box27686_29_gram1895_right : Option (Grid 12) := box27686_29_gram1895_rightRows.map Grid.ofRows
theorem box27686_29_gram1895_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1895_run0 0 0 1 10 (85577842500922) true = box27686_29_gram1895_right := by decide +kernel

def box27686_29_gram1907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1895_right.bind (run row27686Orientation.signs 2 0x9273a273))).map Grid.toRows)
def box27686_29_gram1907_run0 : Option (Grid 12) := box27686_29_gram1907_run0Rows.map Grid.ofRows
theorem box27686_29_gram1907_run0_eq : (box27686_29_gram1895_right.bind (run row27686Orientation.signs 2 0x9273a273)) = box27686_29_gram1907_run0 := by decide +kernel

theorem box27686_29_gram1907_run : box27686_29_gram1895_right.bind (run row27686Orientation.signs 2 0x9273a273) = box27686_29_gram1907_run0 :=
  box27686_29_gram1907_run0_eq

def box27686_29_gram1907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1907_run0 0 0 1 7 (-40357871039510) false).map Grid.toRows)
def box27686_29_gram1907_left : Option (Grid 12) := box27686_29_gram1907_leftRows.map Grid.ofRows
theorem box27686_29_gram1907_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1907_run0 0 0 1 7 (-40357871039510) false = box27686_29_gram1907_left := by decide +kernel

def box27686_29_gram1907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1907_run0 0 0 1 7 (-40357871039510) true).map Grid.toRows)
def box27686_29_gram1907_right : Option (Grid 12) := box27686_29_gram1907_rightRows.map Grid.ofRows
theorem box27686_29_gram1907_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1907_run0 0 0 1 7 (-40357871039510) true = box27686_29_gram1907_right := by decide +kernel

theorem box27686_29_gram1932_run : box27686_29_gram1850_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1850_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1850_right

def box27686_29_gram1932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1850_right 0 0 1 7 (-51388617415179) false).map Grid.toRows)
def box27686_29_gram1932_left : Option (Grid 12) := box27686_29_gram1932_leftRows.map Grid.ofRows
theorem box27686_29_gram1932_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1850_right 0 0 1 7 (-51388617415179) false = box27686_29_gram1932_left := by decide +kernel

def box27686_29_gram1932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1850_right 0 0 1 7 (-51388617415179) true).map Grid.toRows)
def box27686_29_gram1932_right : Option (Grid 12) := box27686_29_gram1932_rightRows.map Grid.ofRows
theorem box27686_29_gram1932_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1850_right 0 0 1 7 (-51388617415179) true = box27686_29_gram1932_right := by decide +kernel

def box27686_29_gram1933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1932_left.bind (run row27686Orientation.signs 7 0xa2733210507375a1a37132717031))).map Grid.toRows)
def box27686_29_gram1933_run0 : Option (Grid 12) := box27686_29_gram1933_run0Rows.map Grid.ofRows
theorem box27686_29_gram1933_run0_eq : (box27686_29_gram1932_left.bind (run row27686Orientation.signs 7 0xa2733210507375a1a37132717031)) = box27686_29_gram1933_run0 := by decide +kernel

theorem box27686_29_gram1933_run : box27686_29_gram1932_left.bind (run row27686Orientation.signs 7 0xa2733210507375a1a37132717031) = box27686_29_gram1933_run0 :=
  box27686_29_gram1933_run0_eq

def box27686_29_gram1933_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1933_run0 0 0 3 7 (103608754035414) false).map Grid.toRows)
def box27686_29_gram1933_left : Option (Grid 12) := box27686_29_gram1933_leftRows.map Grid.ofRows
theorem box27686_29_gram1933_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1933_run0 0 0 3 7 (103608754035414) false = box27686_29_gram1933_left := by decide +kernel

def box27686_29_gram1933_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1933_run0 0 0 3 7 (103608754035414) true).map Grid.toRows)
def box27686_29_gram1933_right : Option (Grid 12) := box27686_29_gram1933_rightRows.map Grid.ofRows
theorem box27686_29_gram1933_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1933_run0 0 0 3 7 (103608754035414) true = box27686_29_gram1933_right := by decide +kernel

def box27686_29_gram1970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1932_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_29_gram1970_run0 : Option (Grid 12) := box27686_29_gram1970_run0Rows.map Grid.ofRows
theorem box27686_29_gram1970_run0_eq : (box27686_29_gram1932_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_29_gram1970_run0 := by decide +kernel

theorem box27686_29_gram1970_run : box27686_29_gram1932_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_29_gram1970_run0 :=
  box27686_29_gram1970_run0_eq

def box27686_29_gram1970_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1970_run0 0 0 3 7 (103608754035414) false).map Grid.toRows)
def box27686_29_gram1970_left : Option (Grid 12) := box27686_29_gram1970_leftRows.map Grid.ofRows
theorem box27686_29_gram1970_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1970_run0 0 0 3 7 (103608754035414) false = box27686_29_gram1970_left := by decide +kernel

def box27686_29_gram1970_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1970_run0 0 0 3 7 (103608754035414) true).map Grid.toRows)
def box27686_29_gram1970_right : Option (Grid 12) := box27686_29_gram1970_rightRows.map Grid.ofRows
theorem box27686_29_gram1970_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1970_run0 0 0 3 7 (103608754035414) true = box27686_29_gram1970_right := by decide +kernel

theorem box27686_29_gram1971_run : box27686_29_gram1970_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1970_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1970_left

def box27686_29_gram1971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1970_left 0 0 1 10 (108078129635756) false).map Grid.toRows)
def box27686_29_gram1971_left : Option (Grid 12) := box27686_29_gram1971_leftRows.map Grid.ofRows
theorem box27686_29_gram1971_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1970_left 0 0 1 10 (108078129635756) false = box27686_29_gram1971_left := by decide +kernel

def box27686_29_gram1971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1970_left 0 0 1 10 (108078129635756) true).map Grid.toRows)
def box27686_29_gram1971_right : Option (Grid 12) := box27686_29_gram1971_rightRows.map Grid.ofRows
theorem box27686_29_gram1971_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1970_left 0 0 1 10 (108078129635756) true = box27686_29_gram1971_right := by decide +kernel

def box27686_29_gram2014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1970_right.bind (run row27686Orientation.signs 3 0x327050737031))).map Grid.toRows)
def box27686_29_gram2014_run0 : Option (Grid 12) := box27686_29_gram2014_run0Rows.map Grid.ofRows
theorem box27686_29_gram2014_run0_eq : (box27686_29_gram1970_right.bind (run row27686Orientation.signs 3 0x327050737031)) = box27686_29_gram2014_run0 := by decide +kernel

theorem box27686_29_gram2014_run : box27686_29_gram1970_right.bind (run row27686Orientation.signs 3 0x327050737031) = box27686_29_gram2014_run0 :=
  box27686_29_gram2014_run0_eq

def box27686_29_gram2014_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2014_run0 0 0 1 10 (108078129635756) false).map Grid.toRows)
def box27686_29_gram2014_left : Option (Grid 12) := box27686_29_gram2014_leftRows.map Grid.ofRows
theorem box27686_29_gram2014_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2014_run0 0 0 1 10 (108078129635756) false = box27686_29_gram2014_left := by decide +kernel

def box27686_29_gram2014_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2014_run0 0 0 1 10 (108078129635756) true).map Grid.toRows)
def box27686_29_gram2014_right : Option (Grid 12) := box27686_29_gram2014_rightRows.map Grid.ofRows
theorem box27686_29_gram2014_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2014_run0 0 0 1 10 (108078129635756) true = box27686_29_gram2014_right := by decide +kernel

theorem box27686_29_gram2045_run : box27686_29_gram1103_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1103_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1103_right

def box27686_29_gram2045_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1103_right 0 0 1 7 (-117573095669196) false).map Grid.toRows)
def box27686_29_gram2045_left : Option (Grid 12) := box27686_29_gram2045_leftRows.map Grid.ofRows
theorem box27686_29_gram2045_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1103_right 0 0 1 7 (-117573095669196) false = box27686_29_gram2045_left := by decide +kernel

def box27686_29_gram2045_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1103_right 0 0 1 7 (-117573095669196) true).map Grid.toRows)
def box27686_29_gram2045_right : Option (Grid 12) := box27686_29_gram2045_rightRows.map Grid.ofRows
theorem box27686_29_gram2045_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1103_right 0 0 1 7 (-117573095669196) true = box27686_29_gram2045_right := by decide +kernel

theorem box27686_29_gram2071_run : box27686_29_gram2045_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2045_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2045_right

def box27686_29_gram2071_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2045_right 0 0 3 7 (68368531466384) false).map Grid.toRows)
def box27686_29_gram2071_left : Option (Grid 12) := box27686_29_gram2071_leftRows.map Grid.ofRows
theorem box27686_29_gram2071_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2045_right 0 0 3 7 (68368531466384) false = box27686_29_gram2071_left := by decide +kernel

def box27686_29_gram2071_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2045_right 0 0 3 7 (68368531466384) true).map Grid.toRows)
def box27686_29_gram2071_right : Option (Grid 12) := box27686_29_gram2071_rightRows.map Grid.ofRows
theorem box27686_29_gram2071_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2045_right 0 0 3 7 (68368531466384) true = box27686_29_gram2071_right := by decide +kernel

theorem box27686_29_gram2072_run : box27686_29_gram2071_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2071_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2071_left

def box27686_29_gram2072_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2071_left 0 0 1 10 (164328847472839) false).map Grid.toRows)
def box27686_29_gram2072_left : Option (Grid 12) := box27686_29_gram2072_leftRows.map Grid.ofRows
theorem box27686_29_gram2072_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2071_left 0 0 1 10 (164328847472839) false = box27686_29_gram2072_left := by decide +kernel

def box27686_29_gram2072_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2071_left 0 0 1 10 (164328847472839) true).map Grid.toRows)
def box27686_29_gram2072_right : Option (Grid 12) := box27686_29_gram2072_rightRows.map Grid.ofRows
theorem box27686_29_gram2072_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2071_left 0 0 1 10 (164328847472839) true = box27686_29_gram2072_right := by decide +kernel

theorem box27686_29_gram2073_run : box27686_29_gram2072_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2072_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2072_left

def box27686_29_gram2073_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2072_left 0 0 1 7 (-73450110166518) false).map Grid.toRows)
def box27686_29_gram2073_left : Option (Grid 12) := box27686_29_gram2073_leftRows.map Grid.ofRows
theorem box27686_29_gram2073_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2072_left 0 0 1 7 (-73450110166518) false = box27686_29_gram2073_left := by decide +kernel

def box27686_29_gram2073_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2072_left 0 0 1 7 (-73450110166518) true).map Grid.toRows)
def box27686_29_gram2073_right : Option (Grid 12) := box27686_29_gram2073_rightRows.map Grid.ofRows
theorem box27686_29_gram2073_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2072_left 0 0 1 7 (-73450110166518) true = box27686_29_gram2073_right := by decide +kernel

theorem box27686_29_gram2074_run : box27686_29_gram2073_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2073_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2073_left

def box27686_29_gram2074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2073_left 0 0 3 7 (44875049753697) false).map Grid.toRows)
def box27686_29_gram2074_left : Option (Grid 12) := box27686_29_gram2074_leftRows.map Grid.ofRows
theorem box27686_29_gram2074_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2073_left 0 0 3 7 (44875049753697) false = box27686_29_gram2074_left := by decide +kernel

def box27686_29_gram2074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2073_left 0 0 3 7 (44875049753697) true).map Grid.toRows)
def box27686_29_gram2074_right : Option (Grid 12) := box27686_29_gram2074_rightRows.map Grid.ofRows
theorem box27686_29_gram2074_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2073_left 0 0 3 7 (44875049753697) true = box27686_29_gram2074_right := by decide +kernel

theorem box27686_29_gram2075_run : box27686_29_gram2074_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2074_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2074_left

def box27686_29_gram2075_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2074_left 0 0 1 10 (141828560338006) false).map Grid.toRows)
def box27686_29_gram2075_left : Option (Grid 12) := box27686_29_gram2075_leftRows.map Grid.ofRows
theorem box27686_29_gram2075_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2074_left 0 0 1 10 (141828560338006) false = box27686_29_gram2075_left := by decide +kernel

def box27686_29_gram2075_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2074_left 0 0 1 10 (141828560338006) true).map Grid.toRows)
def box27686_29_gram2075_right : Option (Grid 12) := box27686_29_gram2075_rightRows.map Grid.ofRows
theorem box27686_29_gram2075_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2074_left 0 0 1 10 (141828560338006) true = box27686_29_gram2075_right := by decide +kernel

def box27686_29_gram2076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2075_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471))).map Grid.toRows)
def box27686_29_gram2076_run0 : Option (Grid 12) := box27686_29_gram2076_run0Rows.map Grid.ofRows
theorem box27686_29_gram2076_run0_eq : (box27686_29_gram2075_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471)) = box27686_29_gram2076_run0 := by decide +kernel

theorem box27686_29_gram2076_run : box27686_29_gram2075_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471) = box27686_29_gram2076_run0 :=
  box27686_29_gram2076_run0_eq

def box27686_29_gram2076_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2076_run0 0 0 1 7 (-95511602917857) false).map Grid.toRows)
def box27686_29_gram2076_left : Option (Grid 12) := box27686_29_gram2076_leftRows.map Grid.ofRows
theorem box27686_29_gram2076_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2076_run0 0 0 1 7 (-95511602917857) false = box27686_29_gram2076_left := by decide +kernel

def box27686_29_gram2076_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2076_run0 0 0 1 7 (-95511602917857) true).map Grid.toRows)
def box27686_29_gram2076_right : Option (Grid 12) := box27686_29_gram2076_rightRows.map Grid.ofRows
theorem box27686_29_gram2076_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2076_run0 0 0 1 7 (-95511602917857) true = box27686_29_gram2076_right := by decide +kernel

def box27686_29_gram2090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2076_right.bind (run row27686Orientation.signs 2 0x95417031))).map Grid.toRows)
def box27686_29_gram2090_run0 : Option (Grid 12) := box27686_29_gram2090_run0Rows.map Grid.ofRows
theorem box27686_29_gram2090_run0_eq : (box27686_29_gram2076_right.bind (run row27686Orientation.signs 2 0x95417031)) = box27686_29_gram2090_run0 := by decide +kernel

theorem box27686_29_gram2090_run : box27686_29_gram2076_right.bind (run row27686Orientation.signs 2 0x95417031) = box27686_29_gram2090_run0 :=
  box27686_29_gram2090_run0_eq

def box27686_29_gram2090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2090_run0 0 0 3 7 (33128308897353) false).map Grid.toRows)
def box27686_29_gram2090_left : Option (Grid 12) := box27686_29_gram2090_leftRows.map Grid.ofRows
theorem box27686_29_gram2090_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2090_run0 0 0 3 7 (33128308897353) false = box27686_29_gram2090_left := by decide +kernel

def box27686_29_gram2090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2090_run0 0 0 3 7 (33128308897353) true).map Grid.toRows)
def box27686_29_gram2090_right : Option (Grid 12) := box27686_29_gram2090_rightRows.map Grid.ofRows
theorem box27686_29_gram2090_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2090_run0 0 0 3 7 (33128308897353) true = box27686_29_gram2090_right := by decide +kernel

def box27686_29_gram2121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2075_right.bind (run row27686Orientation.signs 3 0x43a7a471a351))).map Grid.toRows)
def box27686_29_gram2121_run0 : Option (Grid 12) := box27686_29_gram2121_run0Rows.map Grid.ofRows
theorem box27686_29_gram2121_run0_eq : (box27686_29_gram2075_right.bind (run row27686Orientation.signs 3 0x43a7a471a351)) = box27686_29_gram2121_run0 := by decide +kernel

theorem box27686_29_gram2121_run : box27686_29_gram2075_right.bind (run row27686Orientation.signs 3 0x43a7a471a351) = box27686_29_gram2121_run0 :=
  box27686_29_gram2121_run0_eq

def box27686_29_gram2121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2121_run0 0 0 1 7 (-95511602917857) false).map Grid.toRows)
def box27686_29_gram2121_left : Option (Grid 12) := box27686_29_gram2121_leftRows.map Grid.ofRows
theorem box27686_29_gram2121_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2121_run0 0 0 1 7 (-95511602917857) false = box27686_29_gram2121_left := by decide +kernel

def box27686_29_gram2121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2121_run0 0 0 1 7 (-95511602917857) true).map Grid.toRows)
def box27686_29_gram2121_right : Option (Grid 12) := box27686_29_gram2121_rightRows.map Grid.ofRows
theorem box27686_29_gram2121_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2121_run0 0 0 1 7 (-95511602917857) true = box27686_29_gram2121_right := by decide +kernel

def box27686_29_gram2122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2121_left.bind (run row27686Orientation.signs 6 0xa9419741a341917375a1a471))).map Grid.toRows)
def box27686_29_gram2122_run0 : Option (Grid 12) := box27686_29_gram2122_run0Rows.map Grid.ofRows
theorem box27686_29_gram2122_run0_eq : (box27686_29_gram2121_left.bind (run row27686Orientation.signs 6 0xa9419741a341917375a1a471)) = box27686_29_gram2122_run0 := by decide +kernel

theorem box27686_29_gram2122_run : box27686_29_gram2121_left.bind (run row27686Orientation.signs 6 0xa9419741a341917375a1a471) = box27686_29_gram2122_run0 :=
  box27686_29_gram2122_run0_eq

def box27686_29_gram2122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2122_run0 0 0 3 7 (33128308897353) false).map Grid.toRows)
def box27686_29_gram2122_left : Option (Grid 12) := box27686_29_gram2122_leftRows.map Grid.ofRows
theorem box27686_29_gram2122_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2122_run0 0 0 3 7 (33128308897353) false = box27686_29_gram2122_left := by decide +kernel

def box27686_29_gram2122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2122_run0 0 0 3 7 (33128308897353) true).map Grid.toRows)
def box27686_29_gram2122_right : Option (Grid 12) := box27686_29_gram2122_rightRows.map Grid.ofRows
theorem box27686_29_gram2122_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2122_run0 0 0 3 7 (33128308897353) true = box27686_29_gram2122_right := by decide +kernel

def box27686_29_gram2153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2121_right.bind (run row27686Orientation.signs 5 0x92309541327054717031))).map Grid.toRows)
def box27686_29_gram2153_run0 : Option (Grid 12) := box27686_29_gram2153_run0Rows.map Grid.ofRows
theorem box27686_29_gram2153_run0_eq : (box27686_29_gram2121_right.bind (run row27686Orientation.signs 5 0x92309541327054717031)) = box27686_29_gram2153_run0 := by decide +kernel

theorem box27686_29_gram2153_run : box27686_29_gram2121_right.bind (run row27686Orientation.signs 5 0x92309541327054717031) = box27686_29_gram2153_run0 :=
  box27686_29_gram2153_run0_eq

def box27686_29_gram2153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2153_run0 0 0 3 7 (33128308897353) false).map Grid.toRows)
def box27686_29_gram2153_left : Option (Grid 12) := box27686_29_gram2153_leftRows.map Grid.ofRows
theorem box27686_29_gram2153_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2153_run0 0 0 3 7 (33128308897353) false = box27686_29_gram2153_left := by decide +kernel

def box27686_29_gram2153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2153_run0 0 0 3 7 (33128308897353) true).map Grid.toRows)
def box27686_29_gram2153_right : Option (Grid 12) := box27686_29_gram2153_rightRows.map Grid.ofRows
theorem box27686_29_gram2153_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2153_run0 0 0 3 7 (33128308897353) true = box27686_29_gram2153_right := by decide +kernel

theorem box27686_29_gram2190_run : box27686_29_gram2074_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2074_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2074_right

def box27686_29_gram2190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2074_right 0 0 1 10 (141828560338006) false).map Grid.toRows)
def box27686_29_gram2190_left : Option (Grid 12) := box27686_29_gram2190_leftRows.map Grid.ofRows
theorem box27686_29_gram2190_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2074_right 0 0 1 10 (141828560338006) false = box27686_29_gram2190_left := by decide +kernel

def box27686_29_gram2190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2074_right 0 0 1 10 (141828560338006) true).map Grid.toRows)
def box27686_29_gram2190_right : Option (Grid 12) := box27686_29_gram2190_rightRows.map Grid.ofRows
theorem box27686_29_gram2190_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2074_right 0 0 1 10 (141828560338006) true = box27686_29_gram2190_right := by decide +kernel

def box27686_29_gram2191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2190_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
def box27686_29_gram2191_run0 : Option (Grid 12) := box27686_29_gram2191_run0Rows.map Grid.ofRows
theorem box27686_29_gram2191_run0_eq : (box27686_29_gram2190_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_29_gram2191_run0 := by decide +kernel

theorem box27686_29_gram2191_run : box27686_29_gram2190_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_29_gram2191_run0 :=
  box27686_29_gram2191_run0_eq

def box27686_29_gram2191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2191_run0 0 0 1 7 (-95511602917857) false).map Grid.toRows)
def box27686_29_gram2191_left : Option (Grid 12) := box27686_29_gram2191_leftRows.map Grid.ofRows
theorem box27686_29_gram2191_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2191_run0 0 0 1 7 (-95511602917857) false = box27686_29_gram2191_left := by decide +kernel

def box27686_29_gram2191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2191_run0 0 0 1 7 (-95511602917857) true).map Grid.toRows)
def box27686_29_gram2191_right : Option (Grid 12) := box27686_29_gram2191_rightRows.map Grid.ofRows
theorem box27686_29_gram2191_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2191_run0 0 0 1 7 (-95511602917857) true = box27686_29_gram2191_right := by decide +kernel

def box27686_29_gram2207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2191_right.bind (run row27686Orientation.signs 2 0x954175a1))).map Grid.toRows)
def box27686_29_gram2207_run0 : Option (Grid 12) := box27686_29_gram2207_run0Rows.map Grid.ofRows
theorem box27686_29_gram2207_run0_eq : (box27686_29_gram2191_right.bind (run row27686Orientation.signs 2 0x954175a1)) = box27686_29_gram2207_run0 := by decide +kernel

theorem box27686_29_gram2207_run : box27686_29_gram2191_right.bind (run row27686Orientation.signs 2 0x954175a1) = box27686_29_gram2207_run0 :=
  box27686_29_gram2207_run0_eq

def box27686_29_gram2207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2207_run0 0 0 3 7 (56621790610040) false).map Grid.toRows)
def box27686_29_gram2207_left : Option (Grid 12) := box27686_29_gram2207_leftRows.map Grid.ofRows
theorem box27686_29_gram2207_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2207_run0 0 0 3 7 (56621790610040) false = box27686_29_gram2207_left := by decide +kernel

def box27686_29_gram2207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2207_run0 0 0 3 7 (56621790610040) true).map Grid.toRows)
def box27686_29_gram2207_right : Option (Grid 12) := box27686_29_gram2207_rightRows.map Grid.ofRows
theorem box27686_29_gram2207_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2207_run0 0 0 3 7 (56621790610040) true = box27686_29_gram2207_right := by decide +kernel

theorem box27686_29_gram2244_run : box27686_29_gram2190_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2190_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2190_right

def box27686_29_gram2244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2190_right 0 0 1 7 (-95511602917857) false).map Grid.toRows)
def box27686_29_gram2244_left : Option (Grid 12) := box27686_29_gram2244_leftRows.map Grid.ofRows
theorem box27686_29_gram2244_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2190_right 0 0 1 7 (-95511602917857) false = box27686_29_gram2244_left := by decide +kernel

def box27686_29_gram2244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2190_right 0 0 1 7 (-95511602917857) true).map Grid.toRows)
def box27686_29_gram2244_right : Option (Grid 12) := box27686_29_gram2244_rightRows.map Grid.ofRows
theorem box27686_29_gram2244_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2190_right 0 0 1 7 (-95511602917857) true = box27686_29_gram2244_right := by decide +kernel

def box27686_29_gram2256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2244_right.bind (run row27686Orientation.signs 2 0x954154a1))).map Grid.toRows)
def box27686_29_gram2256_run0 : Option (Grid 12) := box27686_29_gram2256_run0Rows.map Grid.ofRows
theorem box27686_29_gram2256_run0_eq : (box27686_29_gram2244_right.bind (run row27686Orientation.signs 2 0x954154a1)) = box27686_29_gram2256_run0 := by decide +kernel

theorem box27686_29_gram2256_run : box27686_29_gram2244_right.bind (run row27686Orientation.signs 2 0x954154a1) = box27686_29_gram2256_run0 :=
  box27686_29_gram2256_run0_eq

def box27686_29_gram2256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2256_run0 0 0 3 7 (56621790610040) false).map Grid.toRows)
def box27686_29_gram2256_left : Option (Grid 12) := box27686_29_gram2256_leftRows.map Grid.ofRows
theorem box27686_29_gram2256_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2256_run0 0 0 3 7 (56621790610040) false = box27686_29_gram2256_left := by decide +kernel

def box27686_29_gram2256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2256_run0 0 0 3 7 (56621790610040) true).map Grid.toRows)
def box27686_29_gram2256_right : Option (Grid 12) := box27686_29_gram2256_rightRows.map Grid.ofRows
theorem box27686_29_gram2256_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2256_run0 0 0 3 7 (56621790610040) true = box27686_29_gram2256_right := by decide +kernel

def box27686_29_gram2276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2256_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_29_gram2276_run0 : Option (Grid 12) := box27686_29_gram2276_run0Rows.map Grid.ofRows
theorem box27686_29_gram2276_run0_eq : (box27686_29_gram2256_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_29_gram2276_run0 := by decide +kernel

theorem box27686_29_gram2276_run : box27686_29_gram2256_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_29_gram2276_run0 :=
  box27686_29_gram2276_run0_eq

def box27686_29_gram2276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2276_run0 0 0 1 10 (153078703905422) false).map Grid.toRows)
def box27686_29_gram2276_left : Option (Grid 12) := box27686_29_gram2276_leftRows.map Grid.ofRows
theorem box27686_29_gram2276_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2276_run0 0 0 1 10 (153078703905422) false = box27686_29_gram2276_left := by decide +kernel

def box27686_29_gram2276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2276_run0 0 0 1 10 (153078703905422) true).map Grid.toRows)
def box27686_29_gram2276_right : Option (Grid 12) := box27686_29_gram2276_rightRows.map Grid.ofRows
theorem box27686_29_gram2276_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2276_run0 0 0 1 10 (153078703905422) true = box27686_29_gram2276_right := by decide +kernel

theorem box27686_29_gram2297_run : box27686_29_gram2073_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2073_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2073_right

def box27686_29_gram2297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2073_right 0 0 3 7 (44875049753697) false).map Grid.toRows)
def box27686_29_gram2297_left : Option (Grid 12) := box27686_29_gram2297_leftRows.map Grid.ofRows
theorem box27686_29_gram2297_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2073_right 0 0 3 7 (44875049753697) false = box27686_29_gram2297_left := by decide +kernel

def box27686_29_gram2297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2073_right 0 0 3 7 (44875049753697) true).map Grid.toRows)
def box27686_29_gram2297_right : Option (Grid 12) := box27686_29_gram2297_rightRows.map Grid.ofRows
theorem box27686_29_gram2297_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2073_right 0 0 3 7 (44875049753697) true = box27686_29_gram2297_right := by decide +kernel

def box27686_29_gram2298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2297_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_29_gram2298_run0 : Option (Grid 12) := box27686_29_gram2298_run0Rows.map Grid.ofRows
theorem box27686_29_gram2298_run0_eq : (box27686_29_gram2297_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_29_gram2298_run0 := by decide +kernel

theorem box27686_29_gram2298_run : box27686_29_gram2297_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_29_gram2298_run0 :=
  box27686_29_gram2298_run0_eq

def box27686_29_gram2298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2298_run0 0 0 1 10 (141828560338006) false).map Grid.toRows)
def box27686_29_gram2298_left : Option (Grid 12) := box27686_29_gram2298_leftRows.map Grid.ofRows
theorem box27686_29_gram2298_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2298_run0 0 0 1 10 (141828560338006) false = box27686_29_gram2298_left := by decide +kernel

def box27686_29_gram2298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2298_run0 0 0 1 10 (141828560338006) true).map Grid.toRows)
def box27686_29_gram2298_right : Option (Grid 12) := box27686_29_gram2298_rightRows.map Grid.ofRows
theorem box27686_29_gram2298_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2298_run0 0 0 1 10 (141828560338006) true = box27686_29_gram2298_right := by decide +kernel

theorem box27686_29_gram2299_run : box27686_29_gram2298_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2298_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2298_left

def box27686_29_gram2299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2298_left 0 0 1 7 (-51388617415179) false).map Grid.toRows)
def box27686_29_gram2299_left : Option (Grid 12) := box27686_29_gram2299_leftRows.map Grid.ofRows
theorem box27686_29_gram2299_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2298_left 0 0 1 7 (-51388617415179) false = box27686_29_gram2299_left := by decide +kernel

def box27686_29_gram2299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2298_left 0 0 1 7 (-51388617415179) true).map Grid.toRows)
def box27686_29_gram2299_right : Option (Grid 12) := box27686_29_gram2299_rightRows.map Grid.ofRows
theorem box27686_29_gram2299_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2298_left 0 0 1 7 (-51388617415179) true = box27686_29_gram2299_right := by decide +kernel

def box27686_29_gram2300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2299_left.bind (run row27686Orientation.signs 4 0xa94143a7a471a371))).map Grid.toRows)
def box27686_29_gram2300_run0 : Option (Grid 12) := box27686_29_gram2300_run0Rows.map Grid.ofRows
theorem box27686_29_gram2300_run0_eq : (box27686_29_gram2299_left.bind (run row27686Orientation.signs 4 0xa94143a7a471a371)) = box27686_29_gram2300_run0 := by decide +kernel

theorem box27686_29_gram2300_run : box27686_29_gram2299_left.bind (run row27686Orientation.signs 4 0xa94143a7a471a371) = box27686_29_gram2300_run0 :=
  box27686_29_gram2300_run0_eq

def box27686_29_gram2300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2300_run0 0 0 3 7 (33128308897353) false).map Grid.toRows)
def box27686_29_gram2300_left : Option (Grid 12) := box27686_29_gram2300_leftRows.map Grid.ofRows
theorem box27686_29_gram2300_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2300_run0 0 0 3 7 (33128308897353) false = box27686_29_gram2300_left := by decide +kernel

def box27686_29_gram2300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2300_run0 0 0 3 7 (33128308897353) true).map Grid.toRows)
def box27686_29_gram2300_right : Option (Grid 12) := box27686_29_gram2300_rightRows.map Grid.ofRows
theorem box27686_29_gram2300_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2300_run0 0 0 3 7 (33128308897353) true = box27686_29_gram2300_right := by decide +kernel

def box27686_29_gram2301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2300_left.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
def box27686_29_gram2301_run0 : Option (Grid 12) := box27686_29_gram2301_run0Rows.map Grid.ofRows
theorem box27686_29_gram2301_run0_eq : (box27686_29_gram2300_left.bind (run row27686Orientation.signs 1 0x9230)) = box27686_29_gram2301_run0 := by decide +kernel

theorem box27686_29_gram2301_run : box27686_29_gram2300_left.bind (run row27686Orientation.signs 1 0x9230) = box27686_29_gram2301_run0 :=
  box27686_29_gram2301_run0_eq

def box27686_29_gram2301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2301_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
def box27686_29_gram2301_left : Option (Grid 12) := box27686_29_gram2301_leftRows.map Grid.ofRows
theorem box27686_29_gram2301_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2301_run0 0 0 1 10 (130578416770589) false = box27686_29_gram2301_left := by decide +kernel

def box27686_29_gram2301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2301_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
def box27686_29_gram2301_right : Option (Grid 12) := box27686_29_gram2301_rightRows.map Grid.ofRows
theorem box27686_29_gram2301_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2301_run0 0 0 1 10 (130578416770589) true = box27686_29_gram2301_right := by decide +kernel

def box27686_29_gram2309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2301_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_29_gram2309_run0 : Option (Grid 12) := box27686_29_gram2309_run0Rows.map Grid.ofRows
theorem box27686_29_gram2309_run0_eq : (box27686_29_gram2301_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_29_gram2309_run0 := by decide +kernel

theorem box27686_29_gram2309_run : box27686_29_gram2301_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_29_gram2309_run0 :=
  box27686_29_gram2309_run0_eq

def box27686_29_gram2309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2309_run0 0 0 1 7 (-62419363790849) false).map Grid.toRows)
def box27686_29_gram2309_left : Option (Grid 12) := box27686_29_gram2309_leftRows.map Grid.ofRows
theorem box27686_29_gram2309_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2309_run0 0 0 1 7 (-62419363790849) false = box27686_29_gram2309_left := by decide +kernel

def box27686_29_gram2309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2309_run0 0 0 1 7 (-62419363790849) true).map Grid.toRows)
def box27686_29_gram2309_right : Option (Grid 12) := box27686_29_gram2309_rightRows.map Grid.ofRows
theorem box27686_29_gram2309_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2309_run0 0 0 1 7 (-62419363790849) true = box27686_29_gram2309_right := by decide +kernel

theorem box27686_29_gram2326_run : box27686_29_gram2300_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2300_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2300_right

def box27686_29_gram2326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2300_right 0 0 1 10 (130578416770589) false).map Grid.toRows)
def box27686_29_gram2326_left : Option (Grid 12) := box27686_29_gram2326_leftRows.map Grid.ofRows
theorem box27686_29_gram2326_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2300_right 0 0 1 10 (130578416770589) false = box27686_29_gram2326_left := by decide +kernel

def box27686_29_gram2326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2300_right 0 0 1 10 (130578416770589) true).map Grid.toRows)
def box27686_29_gram2326_right : Option (Grid 12) := box27686_29_gram2326_rightRows.map Grid.ofRows
theorem box27686_29_gram2326_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2300_right 0 0 1 10 (130578416770589) true = box27686_29_gram2326_right := by decide +kernel

def box27686_29_gram2349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2299_right.bind (run row27686Orientation.signs 12 0x6372321021739230213032102173537121303210217375a1))).map Grid.toRows)
def box27686_29_gram2349_run0 : Option (Grid 12) := box27686_29_gram2349_run0Rows.map Grid.ofRows
theorem box27686_29_gram2349_run0_eq : (box27686_29_gram2299_right.bind (run row27686Orientation.signs 12 0x6372321021739230213032102173537121303210217375a1)) = box27686_29_gram2349_run0 := by decide +kernel

theorem box27686_29_gram2349_run : box27686_29_gram2299_right.bind (run row27686Orientation.signs 12 0x6372321021739230213032102173537121303210217375a1) = box27686_29_gram2349_run0 :=
  box27686_29_gram2349_run0_eq

def box27686_29_gram2349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2349_run0 0 0 3 7 (33128308897353) false).map Grid.toRows)
def box27686_29_gram2349_left : Option (Grid 12) := box27686_29_gram2349_leftRows.map Grid.ofRows
theorem box27686_29_gram2349_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2349_run0 0 0 3 7 (33128308897353) false = box27686_29_gram2349_left := by decide +kernel

def box27686_29_gram2349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2349_run0 0 0 3 7 (33128308897353) true).map Grid.toRows)
def box27686_29_gram2349_right : Option (Grid 12) := box27686_29_gram2349_rightRows.map Grid.ofRows
theorem box27686_29_gram2349_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2349_run0 0 0 3 7 (33128308897353) true = box27686_29_gram2349_right := by decide +kernel

def box27686_29_gram2350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2349_left.bind (run row27686Orientation.signs 11 0x21303210765361522130321052732173a37153712130))).map Grid.toRows)
def box27686_29_gram2350_run0 : Option (Grid 12) := box27686_29_gram2350_run0Rows.map Grid.ofRows
theorem box27686_29_gram2350_run0_eq : (box27686_29_gram2349_left.bind (run row27686Orientation.signs 11 0x21303210765361522130321052732173a37153712130)) = box27686_29_gram2350_run0 := by decide +kernel

theorem box27686_29_gram2350_run : box27686_29_gram2349_left.bind (run row27686Orientation.signs 11 0x21303210765361522130321052732173a37153712130) = box27686_29_gram2350_run0 :=
  box27686_29_gram2350_run0_eq

def box27686_29_gram2350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2350_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
def box27686_29_gram2350_left : Option (Grid 12) := box27686_29_gram2350_leftRows.map Grid.ofRows
theorem box27686_29_gram2350_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2350_run0 0 0 1 10 (130578416770589) false = box27686_29_gram2350_left := by decide +kernel

def box27686_29_gram2350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2350_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
def box27686_29_gram2350_right : Option (Grid 12) := box27686_29_gram2350_rightRows.map Grid.ofRows
theorem box27686_29_gram2350_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2350_run0 0 0 1 10 (130578416770589) true = box27686_29_gram2350_right := by decide +kernel

def box27686_29_gram2381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2349_right.bind (run row27686Orientation.signs 19 0x3210213032102173a6536352213032105273217321303210a2732173213032102173a3712130))).map Grid.toRows)
def box27686_29_gram2381_run0 : Option (Grid 12) := box27686_29_gram2381_run0Rows.map Grid.ofRows
theorem box27686_29_gram2381_run0_eq : (box27686_29_gram2349_right.bind (run row27686Orientation.signs 19 0x3210213032102173a6536352213032105273217321303210a2732173213032102173a3712130)) = box27686_29_gram2381_run0 := by decide +kernel

theorem box27686_29_gram2381_run : box27686_29_gram2349_right.bind (run row27686Orientation.signs 19 0x3210213032102173a6536352213032105273217321303210a2732173213032102173a3712130) = box27686_29_gram2381_run0 :=
  box27686_29_gram2381_run0_eq

def box27686_29_gram2381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2381_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
def box27686_29_gram2381_left : Option (Grid 12) := box27686_29_gram2381_leftRows.map Grid.ofRows
theorem box27686_29_gram2381_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2381_run0 0 0 1 10 (130578416770589) false = box27686_29_gram2381_left := by decide +kernel

def box27686_29_gram2381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2381_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
def box27686_29_gram2381_right : Option (Grid 12) := box27686_29_gram2381_rightRows.map Grid.ofRows
theorem box27686_29_gram2381_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2381_run0 0 0 1 10 (130578416770589) true = box27686_29_gram2381_right := by decide +kernel

theorem box27686_29_gram2424_run : box27686_29_gram2298_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2298_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2298_right

def box27686_29_gram2424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2298_right 0 0 1 7 (-51388617415179) false).map Grid.toRows)
def box27686_29_gram2424_left : Option (Grid 12) := box27686_29_gram2424_leftRows.map Grid.ofRows
theorem box27686_29_gram2424_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2298_right 0 0 1 7 (-51388617415179) false = box27686_29_gram2424_left := by decide +kernel

def box27686_29_gram2424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2298_right 0 0 1 7 (-51388617415179) true).map Grid.toRows)
def box27686_29_gram2424_right : Option (Grid 12) := box27686_29_gram2424_rightRows.map Grid.ofRows
theorem box27686_29_gram2424_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2298_right 0 0 1 7 (-51388617415179) true = box27686_29_gram2424_right := by decide +kernel

def box27686_29_gram2425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2424_left.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
def box27686_29_gram2425_run0 : Option (Grid 12) := box27686_29_gram2425_run0Rows.map Grid.ofRows
theorem box27686_29_gram2425_run0_eq : (box27686_29_gram2424_left.bind (run row27686Orientation.signs 1 0x9230)) = box27686_29_gram2425_run0 := by decide +kernel

theorem box27686_29_gram2425_run : box27686_29_gram2424_left.bind (run row27686Orientation.signs 1 0x9230) = box27686_29_gram2425_run0 :=
  box27686_29_gram2425_run0_eq

def box27686_29_gram2425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2425_run0 0 0 3 7 (33128308897353) false).map Grid.toRows)
def box27686_29_gram2425_left : Option (Grid 12) := box27686_29_gram2425_leftRows.map Grid.ofRows
theorem box27686_29_gram2425_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2425_run0 0 0 3 7 (33128308897353) false = box27686_29_gram2425_left := by decide +kernel

def box27686_29_gram2425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2425_run0 0 0 3 7 (33128308897353) true).map Grid.toRows)
def box27686_29_gram2425_right : Option (Grid 12) := box27686_29_gram2425_rightRows.map Grid.ofRows
theorem box27686_29_gram2425_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2425_run0 0 0 3 7 (33128308897353) true = box27686_29_gram2425_right := by decide +kernel

def box27686_29_gram2435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2425_right.bind (run row27686Orientation.signs 1 0xa371))).map Grid.toRows)
def box27686_29_gram2435_run0 : Option (Grid 12) := box27686_29_gram2435_run0Rows.map Grid.ofRows
theorem box27686_29_gram2435_run0_eq : (box27686_29_gram2425_right.bind (run row27686Orientation.signs 1 0xa371)) = box27686_29_gram2435_run0 := by decide +kernel

theorem box27686_29_gram2435_run : box27686_29_gram2425_right.bind (run row27686Orientation.signs 1 0xa371) = box27686_29_gram2435_run0 :=
  box27686_29_gram2435_run0_eq

def box27686_29_gram2435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2435_run0 0 0 1 10 (153078703905422) false).map Grid.toRows)
def box27686_29_gram2435_left : Option (Grid 12) := box27686_29_gram2435_leftRows.map Grid.ofRows
theorem box27686_29_gram2435_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2435_run0 0 0 1 10 (153078703905422) false = box27686_29_gram2435_left := by decide +kernel

def box27686_29_gram2435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2435_run0 0 0 1 10 (153078703905422) true).map Grid.toRows)
def box27686_29_gram2435_right : Option (Grid 12) := box27686_29_gram2435_rightRows.map Grid.ofRows
theorem box27686_29_gram2435_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2435_run0 0 0 1 10 (153078703905422) true = box27686_29_gram2435_right := by decide +kernel

theorem box27686_29_gram2467_run : box27686_29_gram2297_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2297_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2297_right

def box27686_29_gram2467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2297_right 0 0 1 10 (141828560338006) false).map Grid.toRows)
def box27686_29_gram2467_left : Option (Grid 12) := box27686_29_gram2467_leftRows.map Grid.ofRows
theorem box27686_29_gram2467_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2297_right 0 0 1 10 (141828560338006) false = box27686_29_gram2467_left := by decide +kernel

def box27686_29_gram2467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2297_right 0 0 1 10 (141828560338006) true).map Grid.toRows)
def box27686_29_gram2467_right : Option (Grid 12) := box27686_29_gram2467_rightRows.map Grid.ofRows
theorem box27686_29_gram2467_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2297_right 0 0 1 10 (141828560338006) true = box27686_29_gram2467_right := by decide +kernel

theorem box27686_29_gram2468_run : box27686_29_gram2467_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2467_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2467_left

def box27686_29_gram2468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2467_left 0 0 1 7 (-51388617415179) false).map Grid.toRows)
def box27686_29_gram2468_left : Option (Grid 12) := box27686_29_gram2468_leftRows.map Grid.ofRows
theorem box27686_29_gram2468_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2467_left 0 0 1 7 (-51388617415179) false = box27686_29_gram2468_left := by decide +kernel

def box27686_29_gram2468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2467_left 0 0 1 7 (-51388617415179) true).map Grid.toRows)
def box27686_29_gram2468_right : Option (Grid 12) := box27686_29_gram2468_rightRows.map Grid.ofRows
theorem box27686_29_gram2468_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2467_left 0 0 1 7 (-51388617415179) true = box27686_29_gram2468_right := by decide +kernel

theorem box27686_29_gram2469_run : box27686_29_gram2468_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2468_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2468_left

def box27686_29_gram2469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2468_left 0 0 3 7 (56621790610040) false).map Grid.toRows)
def box27686_29_gram2469_left : Option (Grid 12) := box27686_29_gram2469_leftRows.map Grid.ofRows
theorem box27686_29_gram2469_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2468_left 0 0 3 7 (56621790610040) false = box27686_29_gram2469_left := by decide +kernel

def box27686_29_gram2469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2468_left 0 0 3 7 (56621790610040) true).map Grid.toRows)
def box27686_29_gram2469_right : Option (Grid 12) := box27686_29_gram2469_rightRows.map Grid.ofRows
theorem box27686_29_gram2469_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2468_left 0 0 3 7 (56621790610040) true = box27686_29_gram2469_right := by decide +kernel

def box27686_29_gram2470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2469_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_29_gram2470_run0 : Option (Grid 12) := box27686_29_gram2470_run0Rows.map Grid.ofRows
theorem box27686_29_gram2470_run0_eq : (box27686_29_gram2469_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_29_gram2470_run0 := by decide +kernel

theorem box27686_29_gram2470_run : box27686_29_gram2469_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_29_gram2470_run0 :=
  box27686_29_gram2470_run0_eq

def box27686_29_gram2470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2470_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
def box27686_29_gram2470_left : Option (Grid 12) := box27686_29_gram2470_leftRows.map Grid.ofRows
theorem box27686_29_gram2470_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2470_run0 0 0 1 10 (130578416770589) false = box27686_29_gram2470_left := by decide +kernel

def box27686_29_gram2470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2470_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
def box27686_29_gram2470_right : Option (Grid 12) := box27686_29_gram2470_rightRows.map Grid.ofRows
theorem box27686_29_gram2470_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2470_run0 0 0 1 10 (130578416770589) true = box27686_29_gram2470_right := by decide +kernel

def box27686_29_gram2518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2468_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_29_gram2518_run0 : Option (Grid 12) := box27686_29_gram2518_run0Rows.map Grid.ofRows
theorem box27686_29_gram2518_run0_eq : (box27686_29_gram2468_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_29_gram2518_run0 := by decide +kernel

theorem box27686_29_gram2518_run : box27686_29_gram2468_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_29_gram2518_run0 :=
  box27686_29_gram2518_run0_eq

def box27686_29_gram2518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2518_run0 0 0 3 7 (56621790610040) false).map Grid.toRows)
def box27686_29_gram2518_left : Option (Grid 12) := box27686_29_gram2518_leftRows.map Grid.ofRows
theorem box27686_29_gram2518_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2518_run0 0 0 3 7 (56621790610040) false = box27686_29_gram2518_left := by decide +kernel

def box27686_29_gram2518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2518_run0 0 0 3 7 (56621790610040) true).map Grid.toRows)
def box27686_29_gram2518_right : Option (Grid 12) := box27686_29_gram2518_rightRows.map Grid.ofRows
theorem box27686_29_gram2518_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2518_run0 0 0 3 7 (56621790610040) true = box27686_29_gram2518_right := by decide +kernel

def box27686_29_gram2519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2518_left.bind (run row27686Orientation.signs 6 0x637232102173923021303270))).map Grid.toRows)
def box27686_29_gram2519_run0 : Option (Grid 12) := box27686_29_gram2519_run0Rows.map Grid.ofRows
theorem box27686_29_gram2519_run0_eq : (box27686_29_gram2518_left.bind (run row27686Orientation.signs 6 0x637232102173923021303270)) = box27686_29_gram2519_run0 := by decide +kernel

theorem box27686_29_gram2519_run : box27686_29_gram2518_left.bind (run row27686Orientation.signs 6 0x637232102173923021303270) = box27686_29_gram2519_run0 :=
  box27686_29_gram2519_run0_eq

def box27686_29_gram2519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2519_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
def box27686_29_gram2519_left : Option (Grid 12) := box27686_29_gram2519_leftRows.map Grid.ofRows
theorem box27686_29_gram2519_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2519_run0 0 0 1 10 (130578416770589) false = box27686_29_gram2519_left := by decide +kernel

def box27686_29_gram2519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2519_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
def box27686_29_gram2519_right : Option (Grid 12) := box27686_29_gram2519_rightRows.map Grid.ofRows
theorem box27686_29_gram2519_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2519_run0 0 0 1 10 (130578416770589) true = box27686_29_gram2519_right := by decide +kernel

def box27686_29_gram2558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2518_right.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
def box27686_29_gram2558_run0 : Option (Grid 12) := box27686_29_gram2558_run0Rows.map Grid.ofRows
theorem box27686_29_gram2558_run0_eq : (box27686_29_gram2518_right.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_29_gram2558_run0 := by decide +kernel

theorem box27686_29_gram2558_run : box27686_29_gram2518_right.bind (run row27686Orientation.signs 2 0x92303270) = box27686_29_gram2558_run0 :=
  box27686_29_gram2558_run0_eq

def box27686_29_gram2558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2558_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
def box27686_29_gram2558_left : Option (Grid 12) := box27686_29_gram2558_leftRows.map Grid.ofRows
theorem box27686_29_gram2558_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2558_run0 0 0 1 10 (130578416770589) false = box27686_29_gram2558_left := by decide +kernel

def box27686_29_gram2558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2558_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
def box27686_29_gram2558_right : Option (Grid 12) := box27686_29_gram2558_rightRows.map Grid.ofRows
theorem box27686_29_gram2558_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2558_run0 0 0 1 10 (130578416770589) true = box27686_29_gram2558_right := by decide +kernel

theorem box27686_29_gram2591_run : box27686_29_gram2467_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2467_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2467_right

def box27686_29_gram2591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2467_right 0 0 1 7 (-51388617415179) false).map Grid.toRows)
def box27686_29_gram2591_left : Option (Grid 12) := box27686_29_gram2591_leftRows.map Grid.ofRows
theorem box27686_29_gram2591_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2467_right 0 0 1 7 (-51388617415179) false = box27686_29_gram2591_left := by decide +kernel

def box27686_29_gram2591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2467_right 0 0 1 7 (-51388617415179) true).map Grid.toRows)
def box27686_29_gram2591_right : Option (Grid 12) := box27686_29_gram2591_rightRows.map Grid.ofRows
theorem box27686_29_gram2591_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2467_right 0 0 1 7 (-51388617415179) true = box27686_29_gram2591_right := by decide +kernel

def box27686_29_gram2592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2591_left.bind (run row27686Orientation.signs 2 0xa4717031))).map Grid.toRows)
def box27686_29_gram2592_run0 : Option (Grid 12) := box27686_29_gram2592_run0Rows.map Grid.ofRows
theorem box27686_29_gram2592_run0_eq : (box27686_29_gram2591_left.bind (run row27686Orientation.signs 2 0xa4717031)) = box27686_29_gram2592_run0 := by decide +kernel

theorem box27686_29_gram2592_run : box27686_29_gram2591_left.bind (run row27686Orientation.signs 2 0xa4717031) = box27686_29_gram2592_run0 :=
  box27686_29_gram2592_run0_eq

def box27686_29_gram2592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2592_run0 0 0 3 7 (56621790610040) false).map Grid.toRows)
def box27686_29_gram2592_left : Option (Grid 12) := box27686_29_gram2592_leftRows.map Grid.ofRows
theorem box27686_29_gram2592_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2592_run0 0 0 3 7 (56621790610040) false = box27686_29_gram2592_left := by decide +kernel

def box27686_29_gram2592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2592_run0 0 0 3 7 (56621790610040) true).map Grid.toRows)
def box27686_29_gram2592_right : Option (Grid 12) := box27686_29_gram2592_rightRows.map Grid.ofRows
theorem box27686_29_gram2592_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2592_run0 0 0 3 7 (56621790610040) true = box27686_29_gram2592_right := by decide +kernel

def box27686_29_gram2593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2592_left.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
def box27686_29_gram2593_run0 : Option (Grid 12) := box27686_29_gram2593_run0Rows.map Grid.ofRows
theorem box27686_29_gram2593_run0_eq : (box27686_29_gram2592_left.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_29_gram2593_run0 := by decide +kernel

theorem box27686_29_gram2593_run : box27686_29_gram2592_left.bind (run row27686Orientation.signs 2 0x92303270) = box27686_29_gram2593_run0 :=
  box27686_29_gram2593_run0_eq

def box27686_29_gram2593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2593_run0 0 0 1 10 (153078703905422) false).map Grid.toRows)
def box27686_29_gram2593_left : Option (Grid 12) := box27686_29_gram2593_leftRows.map Grid.ofRows
theorem box27686_29_gram2593_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2593_run0 0 0 1 10 (153078703905422) false = box27686_29_gram2593_left := by decide +kernel

def box27686_29_gram2593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2593_run0 0 0 1 10 (153078703905422) true).map Grid.toRows)
def box27686_29_gram2593_right : Option (Grid 12) := box27686_29_gram2593_rightRows.map Grid.ofRows
theorem box27686_29_gram2593_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2593_run0 0 0 1 10 (153078703905422) true = box27686_29_gram2593_right := by decide +kernel

def box27686_29_gram2616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2592_right.bind (run row27686Orientation.signs 4 0x923043a7a3713270))).map Grid.toRows)
def box27686_29_gram2616_run0 : Option (Grid 12) := box27686_29_gram2616_run0Rows.map Grid.ofRows
theorem box27686_29_gram2616_run0_eq : (box27686_29_gram2592_right.bind (run row27686Orientation.signs 4 0x923043a7a3713270)) = box27686_29_gram2616_run0 := by decide +kernel

theorem box27686_29_gram2616_run : box27686_29_gram2592_right.bind (run row27686Orientation.signs 4 0x923043a7a3713270) = box27686_29_gram2616_run0 :=
  box27686_29_gram2616_run0_eq

def box27686_29_gram2616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2616_run0 0 0 1 10 (153078703905422) false).map Grid.toRows)
def box27686_29_gram2616_left : Option (Grid 12) := box27686_29_gram2616_leftRows.map Grid.ofRows
theorem box27686_29_gram2616_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2616_run0 0 0 1 10 (153078703905422) false = box27686_29_gram2616_left := by decide +kernel

def box27686_29_gram2616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2616_run0 0 0 1 10 (153078703905422) true).map Grid.toRows)
def box27686_29_gram2616_right : Option (Grid 12) := box27686_29_gram2616_rightRows.map Grid.ofRows
theorem box27686_29_gram2616_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2616_run0 0 0 1 10 (153078703905422) true = box27686_29_gram2616_right := by decide +kernel

def box27686_29_gram2645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2591_right.bind (run row27686Orientation.signs 5 0x9230a0313270a3717031))).map Grid.toRows)
def box27686_29_gram2645_run0 : Option (Grid 12) := box27686_29_gram2645_run0Rows.map Grid.ofRows
theorem box27686_29_gram2645_run0_eq : (box27686_29_gram2591_right.bind (run row27686Orientation.signs 5 0x9230a0313270a3717031)) = box27686_29_gram2645_run0 := by decide +kernel

theorem box27686_29_gram2645_run : box27686_29_gram2591_right.bind (run row27686Orientation.signs 5 0x9230a0313270a3717031) = box27686_29_gram2645_run0 :=
  box27686_29_gram2645_run0_eq

def box27686_29_gram2645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2645_run0 0 0 3 7 (56621790610040) false).map Grid.toRows)
def box27686_29_gram2645_left : Option (Grid 12) := box27686_29_gram2645_leftRows.map Grid.ofRows
theorem box27686_29_gram2645_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2645_run0 0 0 3 7 (56621790610040) false = box27686_29_gram2645_left := by decide +kernel

def box27686_29_gram2645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2645_run0 0 0 3 7 (56621790610040) true).map Grid.toRows)
def box27686_29_gram2645_right : Option (Grid 12) := box27686_29_gram2645_rightRows.map Grid.ofRows
theorem box27686_29_gram2645_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2645_run0 0 0 3 7 (56621790610040) true = box27686_29_gram2645_right := by decide +kernel

def box27686_29_gram2672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2072_right.bind (run row27686Orientation.signs 10 0x507370a2a0319230321075a354a182a1a471a351))).map Grid.toRows)
def box27686_29_gram2672_run0 : Option (Grid 12) := box27686_29_gram2672_run0Rows.map Grid.ofRows
theorem box27686_29_gram2672_run0_eq : (box27686_29_gram2072_right.bind (run row27686Orientation.signs 10 0x507370a2a0319230321075a354a182a1a471a351)) = box27686_29_gram2672_run0 := by decide +kernel

theorem box27686_29_gram2672_run : box27686_29_gram2072_right.bind (run row27686Orientation.signs 10 0x507370a2a0319230321075a354a182a1a471a351) = box27686_29_gram2672_run0 :=
  box27686_29_gram2672_run0_eq

def box27686_29_gram2672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2672_run0 0 0 1 7 (-92124906378654) false).map Grid.toRows)
def box27686_29_gram2672_left : Option (Grid 12) := box27686_29_gram2672_leftRows.map Grid.ofRows
theorem box27686_29_gram2672_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2672_run0 0 0 1 7 (-92124906378654) false = box27686_29_gram2672_left := by decide +kernel

def box27686_29_gram2672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2672_run0 0 0 1 7 (-92124906378654) true).map Grid.toRows)
def box27686_29_gram2672_right : Option (Grid 12) := box27686_29_gram2672_rightRows.map Grid.ofRows
theorem box27686_29_gram2672_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2672_run0 0 0 1 7 (-92124906378654) true = box27686_29_gram2672_right := by decide +kernel

theorem box27686_29_gram2695_run : box27686_29_gram2071_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2071_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2071_right

def box27686_29_gram2695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2071_right 0 0 1 10 (164328847472839) false).map Grid.toRows)
def box27686_29_gram2695_left : Option (Grid 12) := box27686_29_gram2695_leftRows.map Grid.ofRows
theorem box27686_29_gram2695_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2071_right 0 0 1 10 (164328847472839) false = box27686_29_gram2695_left := by decide +kernel

def box27686_29_gram2695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2071_right 0 0 1 10 (164328847472839) true).map Grid.toRows)
def box27686_29_gram2695_right : Option (Grid 12) := box27686_29_gram2695_rightRows.map Grid.ofRows
theorem box27686_29_gram2695_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2071_right 0 0 1 10 (164328847472839) true = box27686_29_gram2695_right := by decide +kernel

theorem box27686_29_gram2696_run : box27686_29_gram2695_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2695_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2695_left

def box27686_29_gram2696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2695_left 0 0 1 7 (-73450110166518) false).map Grid.toRows)
def box27686_29_gram2696_left : Option (Grid 12) := box27686_29_gram2696_leftRows.map Grid.ofRows
theorem box27686_29_gram2696_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2695_left 0 0 1 7 (-73450110166518) false = box27686_29_gram2696_left := by decide +kernel

def box27686_29_gram2696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2695_left 0 0 1 7 (-73450110166518) true).map Grid.toRows)
def box27686_29_gram2696_right : Option (Grid 12) := box27686_29_gram2696_rightRows.map Grid.ofRows
theorem box27686_29_gram2696_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2695_left 0 0 1 7 (-73450110166518) true = box27686_29_gram2696_right := by decide +kernel

def box27686_29_gram2697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2696_left.bind (run row27686Orientation.signs 3 0x923032103271))).map Grid.toRows)
def box27686_29_gram2697_run0 : Option (Grid 12) := box27686_29_gram2697_run0Rows.map Grid.ofRows
theorem box27686_29_gram2697_run0_eq : (box27686_29_gram2696_left.bind (run row27686Orientation.signs 3 0x923032103271)) = box27686_29_gram2697_run0 := by decide +kernel

theorem box27686_29_gram2697_run : box27686_29_gram2696_left.bind (run row27686Orientation.signs 3 0x923032103271) = box27686_29_gram2697_run0 :=
  box27686_29_gram2697_run0_eq

def box27686_29_gram2697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2697_run0 0 0 3 7 (91862013179071) false).map Grid.toRows)
def box27686_29_gram2697_left : Option (Grid 12) := box27686_29_gram2697_leftRows.map Grid.ofRows
theorem box27686_29_gram2697_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2697_run0 0 0 3 7 (91862013179071) false = box27686_29_gram2697_left := by decide +kernel

def box27686_29_gram2697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2697_run0 0 0 3 7 (91862013179071) true).map Grid.toRows)
def box27686_29_gram2697_right : Option (Grid 12) := box27686_29_gram2697_rightRows.map Grid.ofRows
theorem box27686_29_gram2697_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2697_run0 0 0 3 7 (91862013179071) true = box27686_29_gram2697_right := by decide +kernel

theorem box27686_29_gram2698_run : box27686_29_gram2697_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2697_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2697_left

def box27686_29_gram2698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2697_left 0 0 1 10 (141828560338006) false).map Grid.toRows)
def box27686_29_gram2698_left : Option (Grid 12) := box27686_29_gram2698_leftRows.map Grid.ofRows
theorem box27686_29_gram2698_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2697_left 0 0 1 10 (141828560338006) false = box27686_29_gram2698_left := by decide +kernel

def box27686_29_gram2698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2697_left 0 0 1 10 (141828560338006) true).map Grid.toRows)
def box27686_29_gram2698_right : Option (Grid 12) := box27686_29_gram2698_rightRows.map Grid.ofRows
theorem box27686_29_gram2698_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2697_left 0 0 1 10 (141828560338006) true = box27686_29_gram2698_right := by decide +kernel

theorem box27686_29_gram2742_run : box27686_29_gram2696_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2696_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2696_right

def box27686_29_gram2742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2696_right 0 0 3 7 (91862013179071) false).map Grid.toRows)
def box27686_29_gram2742_left : Option (Grid 12) := box27686_29_gram2742_leftRows.map Grid.ofRows
theorem box27686_29_gram2742_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2696_right 0 0 3 7 (91862013179071) false = box27686_29_gram2742_left := by decide +kernel

def box27686_29_gram2742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2696_right 0 0 3 7 (91862013179071) true).map Grid.toRows)
def box27686_29_gram2742_right : Option (Grid 12) := box27686_29_gram2742_rightRows.map Grid.ofRows
theorem box27686_29_gram2742_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2696_right 0 0 3 7 (91862013179071) true = box27686_29_gram2742_right := by decide +kernel

theorem box27686_29_gram2743_run : box27686_29_gram2742_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2742_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2742_left

def box27686_29_gram2743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2742_left 0 0 1 10 (141828560338006) false).map Grid.toRows)
def box27686_29_gram2743_left : Option (Grid 12) := box27686_29_gram2743_leftRows.map Grid.ofRows
theorem box27686_29_gram2743_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2742_left 0 0 1 10 (141828560338006) false = box27686_29_gram2743_left := by decide +kernel

def box27686_29_gram2743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2742_left 0 0 1 10 (141828560338006) true).map Grid.toRows)
def box27686_29_gram2743_right : Option (Grid 12) := box27686_29_gram2743_rightRows.map Grid.ofRows
theorem box27686_29_gram2743_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2742_left 0 0 1 10 (141828560338006) true = box27686_29_gram2743_right := by decide +kernel

theorem box27686_29_gram2744_run : box27686_29_gram2743_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2743_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2743_left

def box27686_29_gram2744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2743_left 0 0 1 7 (-51388617415179) false).map Grid.toRows)
def box27686_29_gram2744_left : Option (Grid 12) := box27686_29_gram2744_leftRows.map Grid.ofRows
theorem box27686_29_gram2744_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2743_left 0 0 1 7 (-51388617415179) false = box27686_29_gram2744_left := by decide +kernel

def box27686_29_gram2744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2743_left 0 0 1 7 (-51388617415179) true).map Grid.toRows)
def box27686_29_gram2744_right : Option (Grid 12) := box27686_29_gram2744_rightRows.map Grid.ofRows
theorem box27686_29_gram2744_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2743_left 0 0 1 7 (-51388617415179) true = box27686_29_gram2744_right := by decide +kernel

theorem box27686_29_gram2745_run : box27686_29_gram2744_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2744_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2744_left

def box27686_29_gram2745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2744_left 0 0 3 7 (80115272322727) false).map Grid.toRows)
def box27686_29_gram2745_left : Option (Grid 12) := box27686_29_gram2745_leftRows.map Grid.ofRows
theorem box27686_29_gram2745_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2744_left 0 0 3 7 (80115272322727) false = box27686_29_gram2745_left := by decide +kernel

def box27686_29_gram2745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2744_left 0 0 3 7 (80115272322727) true).map Grid.toRows)
def box27686_29_gram2745_right : Option (Grid 12) := box27686_29_gram2745_rightRows.map Grid.ofRows
theorem box27686_29_gram2745_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2744_left 0 0 3 7 (80115272322727) true = box27686_29_gram2745_right := by decide +kernel

theorem box27686_29_gram2746_run : box27686_29_gram2745_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2745_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2745_left

def box27686_29_gram2746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2745_left 0 0 1 10 (130578416770589) false).map Grid.toRows)
def box27686_29_gram2746_left : Option (Grid 12) := box27686_29_gram2746_leftRows.map Grid.ofRows
theorem box27686_29_gram2746_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2745_left 0 0 1 10 (130578416770589) false = box27686_29_gram2746_left := by decide +kernel

def box27686_29_gram2746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2745_left 0 0 1 10 (130578416770589) true).map Grid.toRows)
def box27686_29_gram2746_right : Option (Grid 12) := box27686_29_gram2746_rightRows.map Grid.ofRows
theorem box27686_29_gram2746_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2745_left 0 0 1 10 (130578416770589) true = box27686_29_gram2746_right := by decide +kernel

theorem box27686_29_gram2777_run : box27686_29_gram2745_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2745_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2745_right

def box27686_29_gram2777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2745_right 0 0 1 10 (130578416770589) false).map Grid.toRows)
def box27686_29_gram2777_left : Option (Grid 12) := box27686_29_gram2777_leftRows.map Grid.ofRows
theorem box27686_29_gram2777_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2745_right 0 0 1 10 (130578416770589) false = box27686_29_gram2777_left := by decide +kernel

def box27686_29_gram2777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2745_right 0 0 1 10 (130578416770589) true).map Grid.toRows)
def box27686_29_gram2777_right : Option (Grid 12) := box27686_29_gram2777_rightRows.map Grid.ofRows
theorem box27686_29_gram2777_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2745_right 0 0 1 10 (130578416770589) true = box27686_29_gram2777_right := by decide +kernel

theorem box27686_29_gram2806_run : box27686_29_gram2744_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2744_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2744_right

def box27686_29_gram2806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2744_right 0 0 3 7 (80115272322727) false).map Grid.toRows)
def box27686_29_gram2806_left : Option (Grid 12) := box27686_29_gram2806_leftRows.map Grid.ofRows
theorem box27686_29_gram2806_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2744_right 0 0 3 7 (80115272322727) false = box27686_29_gram2806_left := by decide +kernel

def box27686_29_gram2806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2744_right 0 0 3 7 (80115272322727) true).map Grid.toRows)
def box27686_29_gram2806_right : Option (Grid 12) := box27686_29_gram2806_rightRows.map Grid.ofRows
theorem box27686_29_gram2806_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2744_right 0 0 3 7 (80115272322727) true = box27686_29_gram2806_right := by decide +kernel

def box27686_29_gram2807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2806_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_29_gram2807_run0 : Option (Grid 12) := box27686_29_gram2807_run0Rows.map Grid.ofRows
theorem box27686_29_gram2807_run0_eq : (box27686_29_gram2806_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_29_gram2807_run0 := by decide +kernel

theorem box27686_29_gram2807_run : box27686_29_gram2806_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_29_gram2807_run0 :=
  box27686_29_gram2807_run0_eq

def box27686_29_gram2807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2807_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
def box27686_29_gram2807_left : Option (Grid 12) := box27686_29_gram2807_leftRows.map Grid.ofRows
theorem box27686_29_gram2807_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2807_run0 0 0 1 10 (130578416770589) false = box27686_29_gram2807_left := by decide +kernel

def box27686_29_gram2807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2807_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
def box27686_29_gram2807_right : Option (Grid 12) := box27686_29_gram2807_rightRows.map Grid.ofRows
theorem box27686_29_gram2807_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2807_run0 0 0 1 10 (130578416770589) true = box27686_29_gram2807_right := by decide +kernel

theorem box27686_29_gram2851_run : box27686_29_gram2743_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2743_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2743_right

def box27686_29_gram2851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2743_right 0 0 1 7 (-51388617415179) false).map Grid.toRows)
def box27686_29_gram2851_left : Option (Grid 12) := box27686_29_gram2851_leftRows.map Grid.ofRows
theorem box27686_29_gram2851_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2743_right 0 0 1 7 (-51388617415179) false = box27686_29_gram2851_left := by decide +kernel

def box27686_29_gram2851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2743_right 0 0 1 7 (-51388617415179) true).map Grid.toRows)
def box27686_29_gram2851_right : Option (Grid 12) := box27686_29_gram2851_rightRows.map Grid.ofRows
theorem box27686_29_gram2851_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2743_right 0 0 1 7 (-51388617415179) true = box27686_29_gram2851_right := by decide +kernel

theorem box27686_29_gram2852_run : box27686_29_gram2851_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2851_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2851_left

def box27686_29_gram2852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2851_left 0 0 3 7 (80115272322727) false).map Grid.toRows)
def box27686_29_gram2852_left : Option (Grid 12) := box27686_29_gram2852_leftRows.map Grid.ofRows
theorem box27686_29_gram2852_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2851_left 0 0 3 7 (80115272322727) false = box27686_29_gram2852_left := by decide +kernel

def box27686_29_gram2852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2851_left 0 0 3 7 (80115272322727) true).map Grid.toRows)
def box27686_29_gram2852_right : Option (Grid 12) := box27686_29_gram2852_rightRows.map Grid.ofRows
theorem box27686_29_gram2852_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2851_left 0 0 3 7 (80115272322727) true = box27686_29_gram2852_right := by decide +kernel

def box27686_29_gram2853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2852_left.bind (run row27686Orientation.signs 4 0x92303270a3717031))).map Grid.toRows)
def box27686_29_gram2853_run0 : Option (Grid 12) := box27686_29_gram2853_run0Rows.map Grid.ofRows
theorem box27686_29_gram2853_run0_eq : (box27686_29_gram2852_left.bind (run row27686Orientation.signs 4 0x92303270a3717031)) = box27686_29_gram2853_run0 := by decide +kernel

theorem box27686_29_gram2853_run : box27686_29_gram2852_left.bind (run row27686Orientation.signs 4 0x92303270a3717031) = box27686_29_gram2853_run0 :=
  box27686_29_gram2853_run0_eq

def box27686_29_gram2853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2853_run0 0 0 1 10 (153078703905422) false).map Grid.toRows)
def box27686_29_gram2853_left : Option (Grid 12) := box27686_29_gram2853_leftRows.map Grid.ofRows
theorem box27686_29_gram2853_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2853_run0 0 0 1 10 (153078703905422) false = box27686_29_gram2853_left := by decide +kernel

def box27686_29_gram2853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2853_run0 0 0 1 10 (153078703905422) true).map Grid.toRows)
def box27686_29_gram2853_right : Option (Grid 12) := box27686_29_gram2853_rightRows.map Grid.ofRows
theorem box27686_29_gram2853_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2853_run0 0 0 1 10 (153078703905422) true = box27686_29_gram2853_right := by decide +kernel

def box27686_29_gram2854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2853_left.bind (run row27686Orientation.signs 2 0x43a7a471))).map Grid.toRows)
def box27686_29_gram2854_run0 : Option (Grid 12) := box27686_29_gram2854_run0Rows.map Grid.ofRows
theorem box27686_29_gram2854_run0_eq : (box27686_29_gram2853_left.bind (run row27686Orientation.signs 2 0x43a7a471)) = box27686_29_gram2854_run0 := by decide +kernel

theorem box27686_29_gram2854_run : box27686_29_gram2853_left.bind (run row27686Orientation.signs 2 0x43a7a471) = box27686_29_gram2854_run0 :=
  box27686_29_gram2854_run0_eq

def box27686_29_gram2854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2854_run0 0 0 1 7 (-62419363790849) false).map Grid.toRows)
def box27686_29_gram2854_left : Option (Grid 12) := box27686_29_gram2854_leftRows.map Grid.ofRows
theorem box27686_29_gram2854_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2854_run0 0 0 1 7 (-62419363790849) false = box27686_29_gram2854_left := by decide +kernel

def box27686_29_gram2854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2854_run0 0 0 1 7 (-62419363790849) true).map Grid.toRows)
def box27686_29_gram2854_right : Option (Grid 12) := box27686_29_gram2854_rightRows.map Grid.ofRows
theorem box27686_29_gram2854_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2854_run0 0 0 1 7 (-62419363790849) true = box27686_29_gram2854_right := by decide +kernel

theorem box27686_29_gram2908_run : box27686_29_gram2742_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2742_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2742_right

def box27686_29_gram2908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2742_right 0 0 1 10 (141828560338006) false).map Grid.toRows)
def box27686_29_gram2908_left : Option (Grid 12) := box27686_29_gram2908_leftRows.map Grid.ofRows
theorem box27686_29_gram2908_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2742_right 0 0 1 10 (141828560338006) false = box27686_29_gram2908_left := by decide +kernel

def box27686_29_gram2908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2742_right 0 0 1 10 (141828560338006) true).map Grid.toRows)
def box27686_29_gram2908_right : Option (Grid 12) := box27686_29_gram2908_rightRows.map Grid.ofRows
theorem box27686_29_gram2908_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2742_right 0 0 1 10 (141828560338006) true = box27686_29_gram2908_right := by decide +kernel

theorem box27686_29_gram2909_run : box27686_29_gram2908_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2908_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2908_left

def box27686_29_gram2909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2908_left 0 0 1 7 (-51388617415179) false).map Grid.toRows)
def box27686_29_gram2909_left : Option (Grid 12) := box27686_29_gram2909_leftRows.map Grid.ofRows
theorem box27686_29_gram2909_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2908_left 0 0 1 7 (-51388617415179) false = box27686_29_gram2909_left := by decide +kernel

def box27686_29_gram2909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2908_left 0 0 1 7 (-51388617415179) true).map Grid.toRows)
def box27686_29_gram2909_right : Option (Grid 12) := box27686_29_gram2909_rightRows.map Grid.ofRows
theorem box27686_29_gram2909_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2908_left 0 0 1 7 (-51388617415179) true = box27686_29_gram2909_right := by decide +kernel

def box27686_29_gram2992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1102_right.bind (run row27686Orientation.signs 10 0x3210713221303210923021303210213070933271))).map Grid.toRows)
def box27686_29_gram2992_run0 : Option (Grid 12) := box27686_29_gram2992_run0Rows.map Grid.ofRows
theorem box27686_29_gram2992_run0_eq : (box27686_29_gram1102_right.bind (run row27686Orientation.signs 10 0x3210713221303210923021303210213070933271)) = box27686_29_gram2992_run0 := by decide +kernel

theorem box27686_29_gram2992_run : box27686_29_gram1102_right.bind (run row27686Orientation.signs 10 0x3210713221303210923021303210213070933271) = box27686_29_gram2992_run0 :=
  box27686_29_gram2992_run0_eq

def box27686_29_gram2992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2992_run0 0 0 1 10 (119328273203173) false).map Grid.toRows)
def box27686_29_gram2992_left : Option (Grid 12) := box27686_29_gram2992_leftRows.map Grid.ofRows
theorem box27686_29_gram2992_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2992_run0 0 0 1 10 (119328273203173) false = box27686_29_gram2992_left := by decide +kernel

def box27686_29_gram2992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2992_run0 0 0 1 10 (119328273203173) true).map Grid.toRows)
def box27686_29_gram2992_right : Option (Grid 12) := box27686_29_gram2992_rightRows.map Grid.ofRows
theorem box27686_29_gram2992_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2992_run0 0 0 1 10 (119328273203173) true = box27686_29_gram2992_right := by decide +kernel

theorem box27686_29_gram2993_run : box27686_29_gram2992_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2992_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2992_left

def box27686_29_gram2993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2992_left 0 0 3 7 (162342458317132) false).map Grid.toRows)
def box27686_29_gram2993_left : Option (Grid 12) := box27686_29_gram2993_leftRows.map Grid.ofRows
theorem box27686_29_gram2993_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2992_left 0 0 3 7 (162342458317132) false = box27686_29_gram2993_left := by decide +kernel

def box27686_29_gram2993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2992_left 0 0 3 7 (162342458317132) true).map Grid.toRows)
def box27686_29_gram2993_right : Option (Grid 12) := box27686_29_gram2993_rightRows.map Grid.ofRows
theorem box27686_29_gram2993_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2992_left 0 0 3 7 (162342458317132) true = box27686_29_gram2993_right := by decide +kernel

theorem box27686_29_gram2994_run : box27686_29_gram2993_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2993_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2993_left

def box27686_29_gram2994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2993_left 0 0 1 10 (74327698933506) false).map Grid.toRows)
def box27686_29_gram2994_left : Option (Grid 12) := box27686_29_gram2994_leftRows.map Grid.ofRows
theorem box27686_29_gram2994_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2993_left 0 0 1 10 (74327698933506) false = box27686_29_gram2994_left := by decide +kernel

def box27686_29_gram2994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2993_left 0 0 1 10 (74327698933506) true).map Grid.toRows)
def box27686_29_gram2994_right : Option (Grid 12) := box27686_29_gram2994_rightRows.map Grid.ofRows
theorem box27686_29_gram2994_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2993_left 0 0 1 10 (74327698933506) true = box27686_29_gram2994_right := by decide +kernel

theorem box27686_29_gram3006_run : box27686_29_gram2994_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2994_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2994_right

def box27686_29_gram3006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2994_right 0 0 1 7 (-74045583150871) false).map Grid.toRows)
def box27686_29_gram3006_left : Option (Grid 12) := box27686_29_gram3006_leftRows.map Grid.ofRows
theorem box27686_29_gram3006_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2994_right 0 0 1 7 (-74045583150871) false = box27686_29_gram3006_left := by decide +kernel

def box27686_29_gram3006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2994_right 0 0 1 7 (-74045583150871) true).map Grid.toRows)
def box27686_29_gram3006_right : Option (Grid 12) := box27686_29_gram3006_rightRows.map Grid.ofRows
theorem box27686_29_gram3006_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2994_right 0 0 1 7 (-74045583150871) true = box27686_29_gram3006_right := by decide +kernel

theorem box27686_29_gram3008_run : box27686_29_gram3006_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram3006_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram3006_right

def box27686_29_gram3008_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3006_right 0 0 3 7 (138848976604445) false).map Grid.toRows)
def box27686_29_gram3008_left : Option (Grid 12) := box27686_29_gram3008_leftRows.map Grid.ofRows
theorem box27686_29_gram3008_left_eq : splitChild? row27686Orientation.signs box27686_29_gram3006_right 0 0 3 7 (138848976604445) false = box27686_29_gram3008_left := by decide +kernel

def box27686_29_gram3008_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3006_right 0 0 3 7 (138848976604445) true).map Grid.toRows)
def box27686_29_gram3008_right : Option (Grid 12) := box27686_29_gram3008_rightRows.map Grid.ofRows
theorem box27686_29_gram3008_right_eq : splitChild? row27686Orientation.signs box27686_29_gram3006_right 0 0 3 7 (138848976604445) true = box27686_29_gram3008_right := by decide +kernel

def box27686_29_gram3009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3008_left.bind (run row27686Orientation.signs 1 0xa273))).map Grid.toRows)
def box27686_29_gram3009_run0 : Option (Grid 12) := box27686_29_gram3009_run0Rows.map Grid.ofRows
theorem box27686_29_gram3009_run0_eq : (box27686_29_gram3008_left.bind (run row27686Orientation.signs 1 0xa273)) = box27686_29_gram3009_run0 := by decide +kernel

theorem box27686_29_gram3009_run : box27686_29_gram3008_left.bind (run row27686Orientation.signs 1 0xa273) = box27686_29_gram3009_run0 :=
  box27686_29_gram3009_run0_eq

def box27686_29_gram3009_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3009_run0 0 0 1 10 (96827986068339) false).map Grid.toRows)
def box27686_29_gram3009_left : Option (Grid 12) := box27686_29_gram3009_leftRows.map Grid.ofRows
theorem box27686_29_gram3009_left_eq : splitChild? row27686Orientation.signs box27686_29_gram3009_run0 0 0 1 10 (96827986068339) false = box27686_29_gram3009_left := by decide +kernel

def box27686_29_gram3009_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3009_run0 0 0 1 10 (96827986068339) true).map Grid.toRows)
def box27686_29_gram3009_right : Option (Grid 12) := box27686_29_gram3009_rightRows.map Grid.ofRows
theorem box27686_29_gram3009_right_eq : splitChild? row27686Orientation.signs box27686_29_gram3009_run0 0 0 1 10 (96827986068339) true = box27686_29_gram3009_right := by decide +kernel

theorem box27686_29_gram3010_run : box27686_29_gram3009_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram3009_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram3009_left

def box27686_29_gram3010_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3009_left 0 0 1 7 (-51686353907356) false).map Grid.toRows)
def box27686_29_gram3010_left : Option (Grid 12) := box27686_29_gram3010_leftRows.map Grid.ofRows
theorem box27686_29_gram3010_left_eq : splitChild? row27686Orientation.signs box27686_29_gram3009_left 0 0 1 7 (-51686353907356) false = box27686_29_gram3010_left := by decide +kernel

def box27686_29_gram3010_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3009_left 0 0 1 7 (-51686353907356) true).map Grid.toRows)
def box27686_29_gram3010_right : Option (Grid 12) := box27686_29_gram3010_rightRows.map Grid.ofRows
theorem box27686_29_gram3010_right_eq : splitChild? row27686Orientation.signs box27686_29_gram3009_left 0 0 1 7 (-51686353907356) true = box27686_29_gram3010_right := by decide +kernel

def box27686_29_gram3012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3010_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_29_gram3012_run0 : Option (Grid 12) := box27686_29_gram3012_run0Rows.map Grid.ofRows
theorem box27686_29_gram3012_run0_eq : (box27686_29_gram3010_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_29_gram3012_run0 := by decide +kernel

theorem box27686_29_gram3012_run : box27686_29_gram3010_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_29_gram3012_run0 :=
  box27686_29_gram3012_run0_eq

def box27686_29_gram3012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3012_run0 0 0 3 7 (127102235748101) false).map Grid.toRows)
def box27686_29_gram3012_left : Option (Grid 12) := box27686_29_gram3012_leftRows.map Grid.ofRows
theorem box27686_29_gram3012_left_eq : splitChild? row27686Orientation.signs box27686_29_gram3012_run0 0 0 3 7 (127102235748101) false = box27686_29_gram3012_left := by decide +kernel

def box27686_29_gram3012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3012_run0 0 0 3 7 (127102235748101) true).map Grid.toRows)
def box27686_29_gram3012_right : Option (Grid 12) := box27686_29_gram3012_rightRows.map Grid.ofRows
theorem box27686_29_gram3012_right_eq : splitChild? row27686Orientation.signs box27686_29_gram3012_run0 0 0 3 7 (127102235748101) true = box27686_29_gram3012_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
