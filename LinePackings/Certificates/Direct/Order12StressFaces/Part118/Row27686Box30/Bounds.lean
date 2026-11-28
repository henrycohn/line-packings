module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_30_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (209329421742506, 209514139695972)))).map Grid.toRows)
def box27686_30_start : Option (Grid 12) := box27686_30_startRows.map Grid.ofRows
theorem box27686_30_start_eq : (some (angleStart row27686Pattern row27686Cuts (209329421742506, 209514139695972))) = box27686_30_start := by decide +kernel

def box27686_30_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_start.bind (run row27686Orientation.signs 3 0x439091403210))).map Grid.toRows)
def box27686_30_gram0_run0 : Option (Grid 12) := box27686_30_gram0_run0Rows.map Grid.ofRows
theorem box27686_30_gram0_run0_eq : (box27686_30_start.bind (run row27686Orientation.signs 3 0x439091403210)) = box27686_30_gram0_run0 := by decide +kernel

theorem box27686_30_gram0_run : box27686_30_start.bind (run row27686Orientation.signs 3 0x439091403210) = box27686_30_gram0_run0 :=
  box27686_30_gram0_run0_eq

def box27686_30_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram0_run0 0 0 3 7 (21808555706428) false).map Grid.toRows)
def box27686_30_gram0_left : Option (Grid 12) := box27686_30_gram0_leftRows.map Grid.ofRows
theorem box27686_30_gram0_left_eq : splitChild? row27686Orientation.signs box27686_30_gram0_run0 0 0 3 7 (21808555706428) false = box27686_30_gram0_left := by decide +kernel

def box27686_30_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram0_run0 0 0 3 7 (21808555706428) true).map Grid.toRows)
def box27686_30_gram0_right : Option (Grid 12) := box27686_30_gram0_rightRows.map Grid.ofRows
theorem box27686_30_gram0_right_eq : splitChild? row27686Orientation.signs box27686_30_gram0_run0 0 0 3 7 (21808555706428) true = box27686_30_gram0_right := by decide +kernel

theorem box27686_30_gram1_run : box27686_30_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram0_left

def box27686_30_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram0_left 0 0 3 7 (-72044236288344) false).map Grid.toRows)
def box27686_30_gram1_left : Option (Grid 12) := box27686_30_gram1_leftRows.map Grid.ofRows
theorem box27686_30_gram1_left_eq : splitChild? row27686Orientation.signs box27686_30_gram0_left 0 0 3 7 (-72044236288344) false = box27686_30_gram1_left := by decide +kernel

def box27686_30_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram0_left 0 0 3 7 (-72044236288344) true).map Grid.toRows)
def box27686_30_gram1_right : Option (Grid 12) := box27686_30_gram1_rightRows.map Grid.ofRows
theorem box27686_30_gram1_right_eq : splitChild? row27686Orientation.signs box27686_30_gram0_left 0 0 3 7 (-72044236288344) true = box27686_30_gram1_right := by decide +kernel

theorem box27686_30_gram33_run : box27686_30_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1_right

def box27686_30_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1_right 0 0 1 7 (-119695255824787) false).map Grid.toRows)
def box27686_30_gram33_left : Option (Grid 12) := box27686_30_gram33_leftRows.map Grid.ofRows
theorem box27686_30_gram33_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1_right 0 0 1 7 (-119695255824787) false = box27686_30_gram33_left := by decide +kernel

def box27686_30_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1_right 0 0 1 7 (-119695255824787) true).map Grid.toRows)
def box27686_30_gram33_right : Option (Grid 12) := box27686_30_gram33_rightRows.map Grid.ofRows
theorem box27686_30_gram33_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1_right 0 0 1 7 (-119695255824787) true = box27686_30_gram33_right := by decide +kernel

theorem box27686_30_gram34_run : box27686_30_gram33_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram33_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram33_left

def box27686_30_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram33_left 0 0 1 10 (119695255824787) false).map Grid.toRows)
def box27686_30_gram34_left : Option (Grid 12) := box27686_30_gram34_leftRows.map Grid.ofRows
theorem box27686_30_gram34_left_eq : splitChild? row27686Orientation.signs box27686_30_gram33_left 0 0 1 10 (119695255824787) false = box27686_30_gram34_left := by decide +kernel

def box27686_30_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram33_left 0 0 1 10 (119695255824787) true).map Grid.toRows)
def box27686_30_gram34_right : Option (Grid 12) := box27686_30_gram34_rightRows.map Grid.ofRows
theorem box27686_30_gram34_right_eq : splitChild? row27686Orientation.signs box27686_30_gram33_left 0 0 1 10 (119695255824787) true = box27686_30_gram34_right := by decide +kernel

theorem box27686_30_gram35_run : box27686_30_gram34_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram34_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram34_left

def box27686_30_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram34_left 0 0 3 7 (-25117840290958) false).map Grid.toRows)
def box27686_30_gram35_left : Option (Grid 12) := box27686_30_gram35_leftRows.map Grid.ofRows
theorem box27686_30_gram35_left_eq : splitChild? row27686Orientation.signs box27686_30_gram34_left 0 0 3 7 (-25117840290958) false = box27686_30_gram35_left := by decide +kernel

def box27686_30_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram34_left 0 0 3 7 (-25117840290958) true).map Grid.toRows)
def box27686_30_gram35_right : Option (Grid 12) := box27686_30_gram35_rightRows.map Grid.ofRows
theorem box27686_30_gram35_right_eq : splitChild? row27686Orientation.signs box27686_30_gram34_left 0 0 3 7 (-25117840290958) true = box27686_30_gram35_right := by decide +kernel

theorem box27686_30_gram126_run : box27686_30_gram34_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram34_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram34_right

def box27686_30_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram34_right 0 0 3 7 (-25117840290958) false).map Grid.toRows)
def box27686_30_gram126_left : Option (Grid 12) := box27686_30_gram126_leftRows.map Grid.ofRows
theorem box27686_30_gram126_left_eq : splitChild? row27686Orientation.signs box27686_30_gram34_right 0 0 3 7 (-25117840290958) false = box27686_30_gram126_left := by decide +kernel

def box27686_30_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram34_right 0 0 3 7 (-25117840290958) true).map Grid.toRows)
def box27686_30_gram126_right : Option (Grid 12) := box27686_30_gram126_rightRows.map Grid.ofRows
theorem box27686_30_gram126_right_eq : splitChild? row27686Orientation.signs box27686_30_gram34_right 0 0 3 7 (-25117840290958) true = box27686_30_gram126_right := by decide +kernel

theorem box27686_30_gram168_run : box27686_30_gram126_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram126_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram126_right

def box27686_30_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram126_right 0 0 1 10 (164604697760379) false).map Grid.toRows)
def box27686_30_gram168_left : Option (Grid 12) := box27686_30_gram168_leftRows.map Grid.ofRows
theorem box27686_30_gram168_left_eq : splitChild? row27686Orientation.signs box27686_30_gram126_right 0 0 1 10 (164604697760379) false = box27686_30_gram168_left := by decide +kernel

def box27686_30_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram126_right 0 0 1 10 (164604697760379) true).map Grid.toRows)
def box27686_30_gram168_right : Option (Grid 12) := box27686_30_gram168_rightRows.map Grid.ofRows
theorem box27686_30_gram168_right_eq : splitChild? row27686Orientation.signs box27686_30_gram126_right 0 0 1 10 (164604697760379) true = box27686_30_gram168_right := by decide +kernel

theorem box27686_30_gram169_run : box27686_30_gram168_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram168_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram168_left

def box27686_30_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram168_left 0 0 1 7 (-159317358948813) false).map Grid.toRows)
def box27686_30_gram169_left : Option (Grid 12) := box27686_30_gram169_leftRows.map Grid.ofRows
theorem box27686_30_gram169_left_eq : splitChild? row27686Orientation.signs box27686_30_gram168_left 0 0 1 7 (-159317358948813) false = box27686_30_gram169_left := by decide +kernel

def box27686_30_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram168_left 0 0 1 7 (-159317358948813) true).map Grid.toRows)
def box27686_30_gram169_right : Option (Grid 12) := box27686_30_gram169_rightRows.map Grid.ofRows
theorem box27686_30_gram169_right_eq : splitChild? row27686Orientation.signs box27686_30_gram168_left 0 0 1 7 (-159317358948813) true = box27686_30_gram169_right := by decide +kernel

def box27686_30_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram169_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_30_gram171_run0 : Option (Grid 12) := box27686_30_gram171_run0Rows.map Grid.ofRows
theorem box27686_30_gram171_run0_eq : (box27686_30_gram169_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_30_gram171_run0 := by decide +kernel

theorem box27686_30_gram171_run : box27686_30_gram169_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_30_gram171_run0 :=
  box27686_30_gram171_run0_eq

def box27686_30_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram171_run0 0 0 3 7 (-1654642292265) false).map Grid.toRows)
def box27686_30_gram171_left : Option (Grid 12) := box27686_30_gram171_leftRows.map Grid.ofRows
theorem box27686_30_gram171_left_eq : splitChild? row27686Orientation.signs box27686_30_gram171_run0 0 0 3 7 (-1654642292265) false = box27686_30_gram171_left := by decide +kernel

def box27686_30_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram171_run0 0 0 3 7 (-1654642292265) true).map Grid.toRows)
def box27686_30_gram171_right : Option (Grid 12) := box27686_30_gram171_rightRows.map Grid.ofRows
theorem box27686_30_gram171_right_eq : splitChild? row27686Orientation.signs box27686_30_gram171_run0 0 0 3 7 (-1654642292265) true = box27686_30_gram171_right := by decide +kernel

theorem box27686_30_gram172_run : box27686_30_gram171_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram171_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram171_left

def box27686_30_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram171_left 0 0 1 10 (142149976792583) false).map Grid.toRows)
def box27686_30_gram172_left : Option (Grid 12) := box27686_30_gram172_leftRows.map Grid.ofRows
theorem box27686_30_gram172_left_eq : splitChild? row27686Orientation.signs box27686_30_gram171_left 0 0 1 10 (142149976792583) false = box27686_30_gram172_left := by decide +kernel

def box27686_30_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram171_left 0 0 1 10 (142149976792583) true).map Grid.toRows)
def box27686_30_gram172_right : Option (Grid 12) := box27686_30_gram172_rightRows.map Grid.ofRows
theorem box27686_30_gram172_right_eq : splitChild? row27686Orientation.signs box27686_30_gram171_left 0 0 1 10 (142149976792583) true = box27686_30_gram172_right := by decide +kernel

def box27686_30_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram171_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
def box27686_30_gram233_run0 : Option (Grid 12) := box27686_30_gram233_run0Rows.map Grid.ofRows
theorem box27686_30_gram233_run0_eq : (box27686_30_gram171_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_30_gram233_run0 := by decide +kernel

theorem box27686_30_gram233_run : box27686_30_gram171_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_30_gram233_run0 :=
  box27686_30_gram233_run0_eq

def box27686_30_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram233_run0 0 0 1 10 (142149976792583) false).map Grid.toRows)
def box27686_30_gram233_left : Option (Grid 12) := box27686_30_gram233_leftRows.map Grid.ofRows
theorem box27686_30_gram233_left_eq : splitChild? row27686Orientation.signs box27686_30_gram233_run0 0 0 1 10 (142149976792583) false = box27686_30_gram233_left := by decide +kernel

def box27686_30_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram233_run0 0 0 1 10 (142149976792583) true).map Grid.toRows)
def box27686_30_gram233_right : Option (Grid 12) := box27686_30_gram233_rightRows.map Grid.ofRows
theorem box27686_30_gram233_right_eq : splitChild? row27686Orientation.signs box27686_30_gram233_run0 0 0 1 10 (142149976792583) true = box27686_30_gram233_right := by decide +kernel

theorem box27686_30_gram277_run : box27686_30_gram33_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram33_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram33_right

def box27686_30_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram33_right 0 0 1 10 (119695255824787) false).map Grid.toRows)
def box27686_30_gram277_left : Option (Grid 12) := box27686_30_gram277_leftRows.map Grid.ofRows
theorem box27686_30_gram277_left_eq : splitChild? row27686Orientation.signs box27686_30_gram33_right 0 0 1 10 (119695255824787) false = box27686_30_gram277_left := by decide +kernel

def box27686_30_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram33_right 0 0 1 10 (119695255824787) true).map Grid.toRows)
def box27686_30_gram277_right : Option (Grid 12) := box27686_30_gram277_rightRows.map Grid.ofRows
theorem box27686_30_gram277_right_eq : splitChild? row27686Orientation.signs box27686_30_gram33_right 0 0 1 10 (119695255824787) true = box27686_30_gram277_right := by decide +kernel

theorem box27686_30_gram278_run : box27686_30_gram277_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram277_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram277_left

def box27686_30_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram277_left 0 0 3 7 (-25117840290958) false).map Grid.toRows)
def box27686_30_gram278_left : Option (Grid 12) := box27686_30_gram278_leftRows.map Grid.ofRows
theorem box27686_30_gram278_left_eq : splitChild? row27686Orientation.signs box27686_30_gram277_left 0 0 3 7 (-25117840290958) false = box27686_30_gram278_left := by decide +kernel

def box27686_30_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram277_left 0 0 3 7 (-25117840290958) true).map Grid.toRows)
def box27686_30_gram278_right : Option (Grid 12) := box27686_30_gram278_rightRows.map Grid.ofRows
theorem box27686_30_gram278_right_eq : splitChild? row27686Orientation.signs box27686_30_gram277_left 0 0 3 7 (-25117840290958) true = box27686_30_gram278_right := by decide +kernel

theorem box27686_30_gram279_run : box27686_30_gram278_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram278_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram278_left

def box27686_30_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram278_left 0 0 1 7 (-74785813889195) false).map Grid.toRows)
def box27686_30_gram279_left : Option (Grid 12) := box27686_30_gram279_leftRows.map Grid.ofRows
theorem box27686_30_gram279_left_eq : splitChild? row27686Orientation.signs box27686_30_gram278_left 0 0 1 7 (-74785813889195) false = box27686_30_gram279_left := by decide +kernel

def box27686_30_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram278_left 0 0 1 7 (-74785813889195) true).map Grid.toRows)
def box27686_30_gram279_right : Option (Grid 12) := box27686_30_gram279_rightRows.map Grid.ofRows
theorem box27686_30_gram279_right_eq : splitChild? row27686Orientation.signs box27686_30_gram278_left 0 0 1 7 (-74785813889195) true = box27686_30_gram279_right := by decide +kernel

theorem box27686_30_gram280_run : box27686_30_gram279_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram279_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram279_left

def box27686_30_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram279_left 0 0 1 10 (74785813889194) false).map Grid.toRows)
def box27686_30_gram280_left : Option (Grid 12) := box27686_30_gram280_leftRows.map Grid.ofRows
theorem box27686_30_gram280_left_eq : splitChild? row27686Orientation.signs box27686_30_gram279_left 0 0 1 10 (74785813889194) false = box27686_30_gram280_left := by decide +kernel

def box27686_30_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram279_left 0 0 1 10 (74785813889194) true).map Grid.toRows)
def box27686_30_gram280_right : Option (Grid 12) := box27686_30_gram280_rightRows.map Grid.ofRows
theorem box27686_30_gram280_right_eq : splitChild? row27686Orientation.signs box27686_30_gram279_left 0 0 1 10 (74785813889194) true = box27686_30_gram280_right := by decide +kernel

theorem box27686_30_gram292_run : box27686_30_gram280_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram280_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram280_right

def box27686_30_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram280_right 0 0 3 7 (-48581038289651) false).map Grid.toRows)
def box27686_30_gram292_left : Option (Grid 12) := box27686_30_gram292_leftRows.map Grid.ofRows
theorem box27686_30_gram292_left_eq : splitChild? row27686Orientation.signs box27686_30_gram280_right 0 0 3 7 (-48581038289651) false = box27686_30_gram292_left := by decide +kernel

def box27686_30_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram280_right 0 0 3 7 (-48581038289651) true).map Grid.toRows)
def box27686_30_gram292_right : Option (Grid 12) := box27686_30_gram292_rightRows.map Grid.ofRows
theorem box27686_30_gram292_right_eq : splitChild? row27686Orientation.signs box27686_30_gram280_right 0 0 3 7 (-48581038289651) true = box27686_30_gram292_right := by decide +kernel

theorem box27686_30_gram298_run : box27686_30_gram292_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram292_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram292_right

def box27686_30_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram292_right 0 0 1 10 (97240534856990) false).map Grid.toRows)
def box27686_30_gram298_left : Option (Grid 12) := box27686_30_gram298_leftRows.map Grid.ofRows
theorem box27686_30_gram298_left_eq : splitChild? row27686Orientation.signs box27686_30_gram292_right 0 0 1 10 (97240534856990) false = box27686_30_gram298_left := by decide +kernel

def box27686_30_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram292_right 0 0 1 10 (97240534856990) true).map Grid.toRows)
def box27686_30_gram298_right : Option (Grid 12) := box27686_30_gram298_rightRows.map Grid.ofRows
theorem box27686_30_gram298_right_eq : splitChild? row27686Orientation.signs box27686_30_gram292_right 0 0 1 10 (97240534856990) true = box27686_30_gram298_right := by decide +kernel

def box27686_30_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram279_right.bind (run row27686Orientation.signs 3 0x703287317031))).map Grid.toRows)
def box27686_30_gram333_run0 : Option (Grid 12) := box27686_30_gram333_run0Rows.map Grid.ofRows
theorem box27686_30_gram333_run0_eq : (box27686_30_gram279_right.bind (run row27686Orientation.signs 3 0x703287317031)) = box27686_30_gram333_run0 := by decide +kernel

theorem box27686_30_gram333_run : box27686_30_gram279_right.bind (run row27686Orientation.signs 3 0x703287317031) = box27686_30_gram333_run0 :=
  box27686_30_gram333_run0_eq

def box27686_30_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram333_run0 0 0 1 10 (74785813889194) false).map Grid.toRows)
def box27686_30_gram333_left : Option (Grid 12) := box27686_30_gram333_leftRows.map Grid.ofRows
theorem box27686_30_gram333_left_eq : splitChild? row27686Orientation.signs box27686_30_gram333_run0 0 0 1 10 (74785813889194) false = box27686_30_gram333_left := by decide +kernel

def box27686_30_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram333_run0 0 0 1 10 (74785813889194) true).map Grid.toRows)
def box27686_30_gram333_right : Option (Grid 12) := box27686_30_gram333_rightRows.map Grid.ofRows
theorem box27686_30_gram333_right_eq : splitChild? row27686Orientation.signs box27686_30_gram333_run0 0 0 1 10 (74785813889194) true = box27686_30_gram333_right := by decide +kernel

theorem box27686_30_gram345_run : box27686_30_gram333_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram333_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram333_right

def box27686_30_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram333_right 0 0 3 7 (-48581038289651) false).map Grid.toRows)
def box27686_30_gram345_left : Option (Grid 12) := box27686_30_gram345_leftRows.map Grid.ofRows
theorem box27686_30_gram345_left_eq : splitChild? row27686Orientation.signs box27686_30_gram333_right 0 0 3 7 (-48581038289651) false = box27686_30_gram345_left := by decide +kernel

def box27686_30_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram333_right 0 0 3 7 (-48581038289651) true).map Grid.toRows)
def box27686_30_gram345_right : Option (Grid 12) := box27686_30_gram345_rightRows.map Grid.ofRows
theorem box27686_30_gram345_right_eq : splitChild? row27686Orientation.signs box27686_30_gram333_right 0 0 3 7 (-48581038289651) true = box27686_30_gram345_right := by decide +kernel

def box27686_30_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram345_right.bind (run row27686Orientation.signs 13 0x7132213032102173213032102173321021733210217321303270))).map Grid.toRows)
def box27686_30_gram347_run0 : Option (Grid 12) := box27686_30_gram347_run0Rows.map Grid.ofRows
theorem box27686_30_gram347_run0_eq : (box27686_30_gram345_right.bind (run row27686Orientation.signs 13 0x7132213032102173213032102173321021733210217321303270)) = box27686_30_gram347_run0 := by decide +kernel

theorem box27686_30_gram347_run : box27686_30_gram345_right.bind (run row27686Orientation.signs 13 0x7132213032102173213032102173321021733210217321303270) = box27686_30_gram347_run0 :=
  box27686_30_gram347_run0_eq

def box27686_30_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram347_run0 0 0 1 10 (97240534856990) false).map Grid.toRows)
def box27686_30_gram347_left : Option (Grid 12) := box27686_30_gram347_leftRows.map Grid.ofRows
theorem box27686_30_gram347_left_eq : splitChild? row27686Orientation.signs box27686_30_gram347_run0 0 0 1 10 (97240534856990) false = box27686_30_gram347_left := by decide +kernel

def box27686_30_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram347_run0 0 0 1 10 (97240534856990) true).map Grid.toRows)
def box27686_30_gram347_right : Option (Grid 12) := box27686_30_gram347_rightRows.map Grid.ofRows
theorem box27686_30_gram347_right_eq : splitChild? row27686Orientation.signs box27686_30_gram347_run0 0 0 1 10 (97240534856990) true = box27686_30_gram347_right := by decide +kernel

theorem box27686_30_gram364_run : box27686_30_gram278_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram278_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram278_right

def box27686_30_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram278_right 0 0 1 7 (-74785813889195) false).map Grid.toRows)
def box27686_30_gram364_left : Option (Grid 12) := box27686_30_gram364_leftRows.map Grid.ofRows
theorem box27686_30_gram364_left_eq : splitChild? row27686Orientation.signs box27686_30_gram278_right 0 0 1 7 (-74785813889195) false = box27686_30_gram364_left := by decide +kernel

def box27686_30_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram278_right 0 0 1 7 (-74785813889195) true).map Grid.toRows)
def box27686_30_gram364_right : Option (Grid 12) := box27686_30_gram364_rightRows.map Grid.ofRows
theorem box27686_30_gram364_right_eq : splitChild? row27686Orientation.signs box27686_30_gram278_right 0 0 1 7 (-74785813889195) true = box27686_30_gram364_right := by decide +kernel

theorem box27686_30_gram365_run : box27686_30_gram364_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram364_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram364_left

def box27686_30_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram364_left 0 0 1 10 (74785813889194) false).map Grid.toRows)
def box27686_30_gram365_left : Option (Grid 12) := box27686_30_gram365_leftRows.map Grid.ofRows
theorem box27686_30_gram365_left_eq : splitChild? row27686Orientation.signs box27686_30_gram364_left 0 0 1 10 (74785813889194) false = box27686_30_gram365_left := by decide +kernel

def box27686_30_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram364_left 0 0 1 10 (74785813889194) true).map Grid.toRows)
def box27686_30_gram365_right : Option (Grid 12) := box27686_30_gram365_rightRows.map Grid.ofRows
theorem box27686_30_gram365_right_eq : splitChild? row27686Orientation.signs box27686_30_gram364_left 0 0 1 10 (74785813889194) true = box27686_30_gram365_right := by decide +kernel

theorem box27686_30_gram387_run : box27686_30_gram365_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram365_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram365_right

def box27686_30_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram365_right 0 0 3 7 (-1654642292265) false).map Grid.toRows)
def box27686_30_gram387_left : Option (Grid 12) := box27686_30_gram387_leftRows.map Grid.ofRows
theorem box27686_30_gram387_left_eq : splitChild? row27686Orientation.signs box27686_30_gram365_right 0 0 3 7 (-1654642292265) false = box27686_30_gram387_left := by decide +kernel

def box27686_30_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram365_right 0 0 3 7 (-1654642292265) true).map Grid.toRows)
def box27686_30_gram387_right : Option (Grid 12) := box27686_30_gram387_rightRows.map Grid.ofRows
theorem box27686_30_gram387_right_eq : splitChild? row27686Orientation.signs box27686_30_gram365_right 0 0 3 7 (-1654642292265) true = box27686_30_gram387_right := by decide +kernel

theorem box27686_30_gram388_run : box27686_30_gram387_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram387_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram387_left

def box27686_30_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram387_left 0 0 1 10 (97240534856990) false).map Grid.toRows)
def box27686_30_gram388_left : Option (Grid 12) := box27686_30_gram388_leftRows.map Grid.ofRows
theorem box27686_30_gram388_left_eq : splitChild? row27686Orientation.signs box27686_30_gram387_left 0 0 1 10 (97240534856990) false = box27686_30_gram388_left := by decide +kernel

def box27686_30_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram387_left 0 0 1 10 (97240534856990) true).map Grid.toRows)
def box27686_30_gram388_right : Option (Grid 12) := box27686_30_gram388_rightRows.map Grid.ofRows
theorem box27686_30_gram388_right_eq : splitChild? row27686Orientation.signs box27686_30_gram387_left 0 0 1 10 (97240534856990) true = box27686_30_gram388_right := by decide +kernel

def box27686_30_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram388_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
def box27686_30_gram398_run0 : Option (Grid 12) := box27686_30_gram398_run0Rows.map Grid.ofRows
theorem box27686_30_gram398_run0_eq : (box27686_30_gram388_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_30_gram398_run0 := by decide +kernel

theorem box27686_30_gram398_run : box27686_30_gram388_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_30_gram398_run0 :=
  box27686_30_gram398_run0_eq

def box27686_30_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram398_run0 0 0 1 7 (-97240534856991) false).map Grid.toRows)
def box27686_30_gram398_left : Option (Grid 12) := box27686_30_gram398_leftRows.map Grid.ofRows
theorem box27686_30_gram398_left_eq : splitChild? row27686Orientation.signs box27686_30_gram398_run0 0 0 1 7 (-97240534856991) false = box27686_30_gram398_left := by decide +kernel

def box27686_30_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram398_run0 0 0 1 7 (-97240534856991) true).map Grid.toRows)
def box27686_30_gram398_right : Option (Grid 12) := box27686_30_gram398_rightRows.map Grid.ofRows
theorem box27686_30_gram398_right_eq : splitChild? row27686Orientation.signs box27686_30_gram398_run0 0 0 1 7 (-97240534856991) true = box27686_30_gram398_right := by decide +kernel

def box27686_30_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram398_right.bind (run row27686Orientation.signs 10 0x4031923091434371a94195413270437554715371))).map Grid.toRows)
def box27686_30_gram410_run0 : Option (Grid 12) := box27686_30_gram410_run0Rows.map Grid.ofRows
theorem box27686_30_gram410_run0_eq : (box27686_30_gram398_right.bind (run row27686Orientation.signs 10 0x4031923091434371a94195413270437554715371)) = box27686_30_gram410_run0 := by decide +kernel

theorem box27686_30_gram410_run : box27686_30_gram398_right.bind (run row27686Orientation.signs 10 0x4031923091434371a94195413270437554715371) = box27686_30_gram410_run0 :=
  box27686_30_gram410_run0_eq

def box27686_30_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram410_run0 0 0 3 7 (-13386241291612) false).map Grid.toRows)
def box27686_30_gram410_left : Option (Grid 12) := box27686_30_gram410_leftRows.map Grid.ofRows
theorem box27686_30_gram410_left_eq : splitChild? row27686Orientation.signs box27686_30_gram410_run0 0 0 3 7 (-13386241291612) false = box27686_30_gram410_left := by decide +kernel

def box27686_30_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram410_run0 0 0 3 7 (-13386241291612) true).map Grid.toRows)
def box27686_30_gram410_right : Option (Grid 12) := box27686_30_gram410_rightRows.map Grid.ofRows
theorem box27686_30_gram410_right_eq : splitChild? row27686Orientation.signs box27686_30_gram410_run0 0 0 3 7 (-13386241291612) true = box27686_30_gram410_right := by decide +kernel

theorem box27686_30_gram433_run : box27686_30_gram387_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram387_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram387_right

def box27686_30_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram387_right 0 0 1 10 (97240534856990) false).map Grid.toRows)
def box27686_30_gram433_left : Option (Grid 12) := box27686_30_gram433_leftRows.map Grid.ofRows
theorem box27686_30_gram433_left_eq : splitChild? row27686Orientation.signs box27686_30_gram387_right 0 0 1 10 (97240534856990) false = box27686_30_gram433_left := by decide +kernel

def box27686_30_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram387_right 0 0 1 10 (97240534856990) true).map Grid.toRows)
def box27686_30_gram433_right : Option (Grid 12) := box27686_30_gram433_rightRows.map Grid.ofRows
theorem box27686_30_gram433_right_eq : splitChild? row27686Orientation.signs box27686_30_gram387_right 0 0 1 10 (97240534856990) true = box27686_30_gram433_right := by decide +kernel

theorem box27686_30_gram439_run : box27686_30_gram433_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram433_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram433_right

def box27686_30_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram433_right 0 0 1 7 (-97240534856991) false).map Grid.toRows)
def box27686_30_gram439_left : Option (Grid 12) := box27686_30_gram439_leftRows.map Grid.ofRows
theorem box27686_30_gram439_left_eq : splitChild? row27686Orientation.signs box27686_30_gram433_right 0 0 1 7 (-97240534856991) false = box27686_30_gram439_left := by decide +kernel

def box27686_30_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram433_right 0 0 1 7 (-97240534856991) true).map Grid.toRows)
def box27686_30_gram439_right : Option (Grid 12) := box27686_30_gram439_rightRows.map Grid.ofRows
theorem box27686_30_gram439_right_eq : splitChild? row27686Orientation.signs box27686_30_gram433_right 0 0 1 7 (-97240534856991) true = box27686_30_gram439_right := by decide +kernel

theorem box27686_30_gram470_run : box27686_30_gram364_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram364_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram364_right

def box27686_30_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram364_right 0 0 1 10 (74785813889194) false).map Grid.toRows)
def box27686_30_gram470_left : Option (Grid 12) := box27686_30_gram470_leftRows.map Grid.ofRows
theorem box27686_30_gram470_left_eq : splitChild? row27686Orientation.signs box27686_30_gram364_right 0 0 1 10 (74785813889194) false = box27686_30_gram470_left := by decide +kernel

def box27686_30_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram364_right 0 0 1 10 (74785813889194) true).map Grid.toRows)
def box27686_30_gram470_right : Option (Grid 12) := box27686_30_gram470_rightRows.map Grid.ofRows
theorem box27686_30_gram470_right_eq : splitChild? row27686Orientation.signs box27686_30_gram364_right 0 0 1 10 (74785813889194) true = box27686_30_gram470_right := by decide +kernel

theorem box27686_30_gram471_run : box27686_30_gram470_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram470_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram470_left

def box27686_30_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram470_left 0 0 3 7 (-1654642292265) false).map Grid.toRows)
def box27686_30_gram471_left : Option (Grid 12) := box27686_30_gram471_leftRows.map Grid.ofRows
theorem box27686_30_gram471_left_eq : splitChild? row27686Orientation.signs box27686_30_gram470_left 0 0 3 7 (-1654642292265) false = box27686_30_gram471_left := by decide +kernel

def box27686_30_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram470_left 0 0 3 7 (-1654642292265) true).map Grid.toRows)
def box27686_30_gram471_right : Option (Grid 12) := box27686_30_gram471_rightRows.map Grid.ofRows
theorem box27686_30_gram471_right_eq : splitChild? row27686Orientation.signs box27686_30_gram470_left 0 0 3 7 (-1654642292265) true = box27686_30_gram471_right := by decide +kernel

def box27686_30_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram471_left.bind (run row27686Orientation.signs 3 0x327070327031))).map Grid.toRows)
def box27686_30_gram472_run0 : Option (Grid 12) := box27686_30_gram472_run0Rows.map Grid.ofRows
theorem box27686_30_gram472_run0_eq : (box27686_30_gram471_left.bind (run row27686Orientation.signs 3 0x327070327031)) = box27686_30_gram472_run0 := by decide +kernel

theorem box27686_30_gram472_run : box27686_30_gram471_left.bind (run row27686Orientation.signs 3 0x327070327031) = box27686_30_gram472_run0 :=
  box27686_30_gram472_run0_eq

def box27686_30_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram472_run0 0 0 1 10 (52331092921398) false).map Grid.toRows)
def box27686_30_gram472_left : Option (Grid 12) := box27686_30_gram472_leftRows.map Grid.ofRows
theorem box27686_30_gram472_left_eq : splitChild? row27686Orientation.signs box27686_30_gram472_run0 0 0 1 10 (52331092921398) false = box27686_30_gram472_left := by decide +kernel

def box27686_30_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram472_run0 0 0 1 10 (52331092921398) true).map Grid.toRows)
def box27686_30_gram472_right : Option (Grid 12) := box27686_30_gram472_rightRows.map Grid.ofRows
theorem box27686_30_gram472_right_eq : splitChild? row27686Orientation.signs box27686_30_gram472_run0 0 0 1 10 (52331092921398) true = box27686_30_gram472_right := by decide +kernel

def box27686_30_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram471_right.bind (run row27686Orientation.signs 3 0x327070327031))).map Grid.toRows)
def box27686_30_gram487_run0 : Option (Grid 12) := box27686_30_gram487_run0Rows.map Grid.ofRows
theorem box27686_30_gram487_run0_eq : (box27686_30_gram471_right.bind (run row27686Orientation.signs 3 0x327070327031)) = box27686_30_gram487_run0 := by decide +kernel

theorem box27686_30_gram487_run : box27686_30_gram471_right.bind (run row27686Orientation.signs 3 0x327070327031) = box27686_30_gram487_run0 :=
  box27686_30_gram487_run0_eq

def box27686_30_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram487_run0 0 0 1 7 (-52331092921399) false).map Grid.toRows)
def box27686_30_gram487_left : Option (Grid 12) := box27686_30_gram487_leftRows.map Grid.ofRows
theorem box27686_30_gram487_left_eq : splitChild? row27686Orientation.signs box27686_30_gram487_run0 0 0 1 7 (-52331092921399) false = box27686_30_gram487_left := by decide +kernel

def box27686_30_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram487_run0 0 0 1 7 (-52331092921399) true).map Grid.toRows)
def box27686_30_gram487_right : Option (Grid 12) := box27686_30_gram487_rightRows.map Grid.ofRows
theorem box27686_30_gram487_right_eq : splitChild? row27686Orientation.signs box27686_30_gram487_run0 0 0 1 7 (-52331092921399) true = box27686_30_gram487_right := by decide +kernel

theorem box27686_30_gram508_run : box27686_30_gram470_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram470_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram470_right

def box27686_30_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram470_right 0 0 3 7 (-1654642292265) false).map Grid.toRows)
def box27686_30_gram508_left : Option (Grid 12) := box27686_30_gram508_leftRows.map Grid.ofRows
theorem box27686_30_gram508_left_eq : splitChild? row27686Orientation.signs box27686_30_gram470_right 0 0 3 7 (-1654642292265) false = box27686_30_gram508_left := by decide +kernel

def box27686_30_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram470_right 0 0 3 7 (-1654642292265) true).map Grid.toRows)
def box27686_30_gram508_right : Option (Grid 12) := box27686_30_gram508_rightRows.map Grid.ofRows
theorem box27686_30_gram508_right_eq : splitChild? row27686Orientation.signs box27686_30_gram470_right 0 0 3 7 (-1654642292265) true = box27686_30_gram508_right := by decide +kernel

def box27686_30_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram508_left.bind (run row27686Orientation.signs 6 0x327087a375a37032a3717031))).map Grid.toRows)
def box27686_30_gram509_run0 : Option (Grid 12) := box27686_30_gram509_run0Rows.map Grid.ofRows
theorem box27686_30_gram509_run0_eq : (box27686_30_gram508_left.bind (run row27686Orientation.signs 6 0x327087a375a37032a3717031)) = box27686_30_gram509_run0 := by decide +kernel

theorem box27686_30_gram509_run : box27686_30_gram508_left.bind (run row27686Orientation.signs 6 0x327087a375a37032a3717031) = box27686_30_gram509_run0 :=
  box27686_30_gram509_run0_eq

def box27686_30_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram509_run0 0 0 1 10 (97240534856990) false).map Grid.toRows)
def box27686_30_gram509_left : Option (Grid 12) := box27686_30_gram509_leftRows.map Grid.ofRows
theorem box27686_30_gram509_left_eq : splitChild? row27686Orientation.signs box27686_30_gram509_run0 0 0 1 10 (97240534856990) false = box27686_30_gram509_left := by decide +kernel

def box27686_30_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram509_run0 0 0 1 10 (97240534856990) true).map Grid.toRows)
def box27686_30_gram509_right : Option (Grid 12) := box27686_30_gram509_rightRows.map Grid.ofRows
theorem box27686_30_gram509_right_eq : splitChild? row27686Orientation.signs box27686_30_gram509_run0 0 0 1 10 (97240534856990) true = box27686_30_gram509_right := by decide +kernel

def box27686_30_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram509_right.bind (run row27686Orientation.signs 25 0x9230213032102173213032102173713275a12130321021732130321021732130321021732130321021732130321021732130))).map Grid.toRows)
def box27686_30_gram523_run0 : Option (Grid 12) := box27686_30_gram523_run0Rows.map Grid.ofRows
theorem box27686_30_gram523_run0_eq : (box27686_30_gram509_right.bind (run row27686Orientation.signs 25 0x9230213032102173213032102173713275a12130321021732130321021732130321021732130321021732130321021732130)) = box27686_30_gram523_run0 := by decide +kernel

theorem box27686_30_gram523_run : box27686_30_gram509_right.bind (run row27686Orientation.signs 25 0x9230213032102173213032102173713275a12130321021732130321021732130321021732130321021732130321021732130) = box27686_30_gram523_run0 :=
  box27686_30_gram523_run0_eq

def box27686_30_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram523_run0 0 0 1 7 (-53371718615244) false).map Grid.toRows)
def box27686_30_gram523_left : Option (Grid 12) := box27686_30_gram523_leftRows.map Grid.ofRows
theorem box27686_30_gram523_left_eq : splitChild? row27686Orientation.signs box27686_30_gram523_run0 0 0 1 7 (-53371718615244) false = box27686_30_gram523_left := by decide +kernel

def box27686_30_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram523_run0 0 0 1 7 (-53371718615244) true).map Grid.toRows)
def box27686_30_gram523_right : Option (Grid 12) := box27686_30_gram523_rightRows.map Grid.ofRows
theorem box27686_30_gram523_right_eq : splitChild? row27686Orientation.signs box27686_30_gram523_run0 0 0 1 7 (-53371718615244) true = box27686_30_gram523_right := by decide +kernel

def box27686_30_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram523_left.bind (run row27686Orientation.signs 6 0x40314371a94143a7a471a371))).map Grid.toRows)
def box27686_30_gram524_run0 : Option (Grid 12) := box27686_30_gram524_run0Rows.map Grid.ofRows
theorem box27686_30_gram524_run0_eq : (box27686_30_gram523_left.bind (run row27686Orientation.signs 6 0x40314371a94143a7a471a371)) = box27686_30_gram524_run0 := by decide +kernel

theorem box27686_30_gram524_run : box27686_30_gram523_left.bind (run row27686Orientation.signs 6 0x40314371a94143a7a471a371) = box27686_30_gram524_run0 :=
  box27686_30_gram524_run0_eq

def box27686_30_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram524_run0 0 0 3 7 (-13386241291612) false).map Grid.toRows)
def box27686_30_gram524_left : Option (Grid 12) := box27686_30_gram524_leftRows.map Grid.ofRows
theorem box27686_30_gram524_left_eq : splitChild? row27686Orientation.signs box27686_30_gram524_run0 0 0 3 7 (-13386241291612) false = box27686_30_gram524_left := by decide +kernel

def box27686_30_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram524_run0 0 0 3 7 (-13386241291612) true).map Grid.toRows)
def box27686_30_gram524_right : Option (Grid 12) := box27686_30_gram524_rightRows.map Grid.ofRows
theorem box27686_30_gram524_right_eq : splitChild? row27686Orientation.signs box27686_30_gram524_run0 0 0 3 7 (-13386241291612) true = box27686_30_gram524_right := by decide +kernel

def box27686_30_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram508_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_30_gram548_run0 : Option (Grid 12) := box27686_30_gram548_run0Rows.map Grid.ofRows
theorem box27686_30_gram548_run0_eq : (box27686_30_gram508_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_30_gram548_run0 := by decide +kernel

theorem box27686_30_gram548_run : box27686_30_gram508_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_30_gram548_run0 :=
  box27686_30_gram548_run0_eq

def box27686_30_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram548_run0 0 0 1 7 (-52331092921399) false).map Grid.toRows)
def box27686_30_gram548_left : Option (Grid 12) := box27686_30_gram548_leftRows.map Grid.ofRows
theorem box27686_30_gram548_left_eq : splitChild? row27686Orientation.signs box27686_30_gram548_run0 0 0 1 7 (-52331092921399) false = box27686_30_gram548_left := by decide +kernel

def box27686_30_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram548_run0 0 0 1 7 (-52331092921399) true).map Grid.toRows)
def box27686_30_gram548_right : Option (Grid 12) := box27686_30_gram548_rightRows.map Grid.ofRows
theorem box27686_30_gram548_right_eq : splitChild? row27686Orientation.signs box27686_30_gram548_run0 0 0 1 7 (-52331092921399) true = box27686_30_gram548_right := by decide +kernel

def box27686_30_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram548_left.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
def box27686_30_gram549_run0 : Option (Grid 12) := box27686_30_gram549_run0Rows.map Grid.ofRows
theorem box27686_30_gram549_run0_eq : (box27686_30_gram548_left.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_30_gram549_run0 := by decide +kernel

theorem box27686_30_gram549_run : box27686_30_gram548_left.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_30_gram549_run0 :=
  box27686_30_gram549_run0_eq

def box27686_30_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram549_run0 0 0 1 10 (97240534856990) false).map Grid.toRows)
def box27686_30_gram549_left : Option (Grid 12) := box27686_30_gram549_leftRows.map Grid.ofRows
theorem box27686_30_gram549_left_eq : splitChild? row27686Orientation.signs box27686_30_gram549_run0 0 0 1 10 (97240534856990) false = box27686_30_gram549_left := by decide +kernel

def box27686_30_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram549_run0 0 0 1 10 (97240534856990) true).map Grid.toRows)
def box27686_30_gram549_right : Option (Grid 12) := box27686_30_gram549_rightRows.map Grid.ofRows
theorem box27686_30_gram549_right_eq : splitChild? row27686Orientation.signs box27686_30_gram549_run0 0 0 1 10 (97240534856990) true = box27686_30_gram549_right := by decide +kernel

def box27686_30_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram549_right.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
def box27686_30_gram557_run0 : Option (Grid 12) := box27686_30_gram557_run0Rows.map Grid.ofRows
theorem box27686_30_gram557_run0_eq : (box27686_30_gram549_right.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_30_gram557_run0 := by decide +kernel

theorem box27686_30_gram557_run : box27686_30_gram549_right.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_30_gram557_run0 :=
  box27686_30_gram557_run0_eq

def box27686_30_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram557_run0 0 0 3 7 (10076956707081) false).map Grid.toRows)
def box27686_30_gram557_left : Option (Grid 12) := box27686_30_gram557_leftRows.map Grid.ofRows
theorem box27686_30_gram557_left_eq : splitChild? row27686Orientation.signs box27686_30_gram557_run0 0 0 3 7 (10076956707081) false = box27686_30_gram557_left := by decide +kernel

def box27686_30_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram557_run0 0 0 3 7 (10076956707081) true).map Grid.toRows)
def box27686_30_gram557_right : Option (Grid 12) := box27686_30_gram557_rightRows.map Grid.ofRows
theorem box27686_30_gram557_right_eq : splitChild? row27686Orientation.signs box27686_30_gram557_run0 0 0 3 7 (10076956707081) true = box27686_30_gram557_right := by decide +kernel

def box27686_30_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram548_right.bind (run row27686Orientation.signs 12 0x2173213032102173321021732130321087a32173a3712130))).map Grid.toRows)
def box27686_30_gram580_run0 : Option (Grid 12) := box27686_30_gram580_run0Rows.map Grid.ofRows
theorem box27686_30_gram580_run0_eq : (box27686_30_gram548_right.bind (run row27686Orientation.signs 12 0x2173213032102173321021732130321087a32173a3712130)) = box27686_30_gram580_run0 := by decide +kernel

theorem box27686_30_gram580_run : box27686_30_gram548_right.bind (run row27686Orientation.signs 12 0x2173213032102173321021732130321087a32173a3712130) = box27686_30_gram580_run0 :=
  box27686_30_gram580_run0_eq

def box27686_30_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram580_run0 0 0 1 10 (97240534856990) false).map Grid.toRows)
def box27686_30_gram580_left : Option (Grid 12) := box27686_30_gram580_leftRows.map Grid.ofRows
theorem box27686_30_gram580_left_eq : splitChild? row27686Orientation.signs box27686_30_gram580_run0 0 0 1 10 (97240534856990) false = box27686_30_gram580_left := by decide +kernel

def box27686_30_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram580_run0 0 0 1 10 (97240534856990) true).map Grid.toRows)
def box27686_30_gram580_right : Option (Grid 12) := box27686_30_gram580_rightRows.map Grid.ofRows
theorem box27686_30_gram580_right_eq : splitChild? row27686Orientation.signs box27686_30_gram580_run0 0 0 1 10 (97240534856990) true = box27686_30_gram580_right := by decide +kernel

theorem box27686_30_gram601_run : box27686_30_gram277_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram277_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram277_right

def box27686_30_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram277_right 0 0 3 7 (-25117840290958) false).map Grid.toRows)
def box27686_30_gram601_left : Option (Grid 12) := box27686_30_gram601_leftRows.map Grid.ofRows
theorem box27686_30_gram601_left_eq : splitChild? row27686Orientation.signs box27686_30_gram277_right 0 0 3 7 (-25117840290958) false = box27686_30_gram601_left := by decide +kernel

def box27686_30_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram277_right 0 0 3 7 (-25117840290958) true).map Grid.toRows)
def box27686_30_gram601_right : Option (Grid 12) := box27686_30_gram601_rightRows.map Grid.ofRows
theorem box27686_30_gram601_right_eq : splitChild? row27686Orientation.signs box27686_30_gram277_right 0 0 3 7 (-25117840290958) true = box27686_30_gram601_right := by decide +kernel

def box27686_30_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram601_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
def box27686_30_gram602_run0 : Option (Grid 12) := box27686_30_gram602_run0Rows.map Grid.ofRows
theorem box27686_30_gram602_run0_eq : (box27686_30_gram601_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_30_gram602_run0 := by decide +kernel

theorem box27686_30_gram602_run : box27686_30_gram601_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_30_gram602_run0 :=
  box27686_30_gram602_run0_eq

def box27686_30_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram602_run0 0 0 1 10 (158901846509920) false).map Grid.toRows)
def box27686_30_gram602_left : Option (Grid 12) := box27686_30_gram602_leftRows.map Grid.ofRows
theorem box27686_30_gram602_left_eq : splitChild? row27686Orientation.signs box27686_30_gram602_run0 0 0 1 10 (158901846509920) false = box27686_30_gram602_left := by decide +kernel

def box27686_30_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram602_run0 0 0 1 10 (158901846509920) true).map Grid.toRows)
def box27686_30_gram602_right : Option (Grid 12) := box27686_30_gram602_rightRows.map Grid.ofRows
theorem box27686_30_gram602_right_eq : splitChild? row27686Orientation.signs box27686_30_gram602_run0 0 0 1 10 (158901846509920) true = box27686_30_gram602_right := by decide +kernel

theorem box27686_30_gram603_run : box27686_30_gram602_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram602_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram602_left

def box27686_30_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram602_left 0 0 1 7 (-83578176044127) false).map Grid.toRows)
def box27686_30_gram603_left : Option (Grid 12) := box27686_30_gram603_leftRows.map Grid.ofRows
theorem box27686_30_gram603_left_eq : splitChild? row27686Orientation.signs box27686_30_gram602_left 0 0 1 7 (-83578176044127) false = box27686_30_gram603_left := by decide +kernel

def box27686_30_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram602_left 0 0 1 7 (-83578176044127) true).map Grid.toRows)
def box27686_30_gram603_right : Option (Grid 12) := box27686_30_gram603_rightRows.map Grid.ofRows
theorem box27686_30_gram603_right_eq : splitChild? row27686Orientation.signs box27686_30_gram602_left 0 0 1 7 (-83578176044127) true = box27686_30_gram603_right := by decide +kernel

def box27686_30_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram603_left.bind (run row27686Orientation.signs 5 0x4375957475a154a1a471))).map Grid.toRows)
def box27686_30_gram604_run0 : Option (Grid 12) := box27686_30_gram604_run0Rows.map Grid.ofRows
theorem box27686_30_gram604_run0_eq : (box27686_30_gram603_left.bind (run row27686Orientation.signs 5 0x4375957475a154a1a471)) = box27686_30_gram604_run0 := by decide +kernel

theorem box27686_30_gram604_run : box27686_30_gram603_left.bind (run row27686Orientation.signs 5 0x4375957475a154a1a471) = box27686_30_gram604_run0 :=
  box27686_30_gram604_run0_eq

def box27686_30_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram604_run0 0 0 1 10 (139298551167353) false).map Grid.toRows)
def box27686_30_gram604_left : Option (Grid 12) := box27686_30_gram604_leftRows.map Grid.ofRows
theorem box27686_30_gram604_left_eq : splitChild? row27686Orientation.signs box27686_30_gram604_run0 0 0 1 10 (139298551167353) false = box27686_30_gram604_left := by decide +kernel

def box27686_30_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram604_run0 0 0 1 10 (139298551167353) true).map Grid.toRows)
def box27686_30_gram604_right : Option (Grid 12) := box27686_30_gram604_rightRows.map Grid.ofRows
theorem box27686_30_gram604_right_eq : splitChild? row27686Orientation.signs box27686_30_gram604_run0 0 0 1 10 (139298551167353) true = box27686_30_gram604_right := by decide +kernel

theorem box27686_30_gram605_run : box27686_30_gram604_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram604_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram604_left

def box27686_30_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram604_left 0 0 1 7 (-101636715934457) false).map Grid.toRows)
def box27686_30_gram605_left : Option (Grid 12) := box27686_30_gram605_leftRows.map Grid.ofRows
theorem box27686_30_gram605_left_eq : splitChild? row27686Orientation.signs box27686_30_gram604_left 0 0 1 7 (-101636715934457) false = box27686_30_gram605_left := by decide +kernel

def box27686_30_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram604_left 0 0 1 7 (-101636715934457) true).map Grid.toRows)
def box27686_30_gram605_right : Option (Grid 12) := box27686_30_gram605_rightRows.map Grid.ofRows
theorem box27686_30_gram605_right_eq : splitChild? row27686Orientation.signs box27686_30_gram604_left 0 0 1 7 (-101636715934457) true = box27686_30_gram605_right := by decide +kernel

theorem box27686_30_gram673_run : box27686_30_gram601_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram601_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram601_right

def box27686_30_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram601_right 0 0 1 7 (-74785813889195) false).map Grid.toRows)
def box27686_30_gram673_left : Option (Grid 12) := box27686_30_gram673_leftRows.map Grid.ofRows
theorem box27686_30_gram673_left_eq : splitChild? row27686Orientation.signs box27686_30_gram601_right 0 0 1 7 (-74785813889195) false = box27686_30_gram673_left := by decide +kernel

def box27686_30_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram601_right 0 0 1 7 (-74785813889195) true).map Grid.toRows)
def box27686_30_gram673_right : Option (Grid 12) := box27686_30_gram673_rightRows.map Grid.ofRows
theorem box27686_30_gram673_right_eq : splitChild? row27686Orientation.signs box27686_30_gram601_right 0 0 1 7 (-74785813889195) true = box27686_30_gram673_right := by decide +kernel

theorem box27686_30_gram674_run : box27686_30_gram673_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram673_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram673_left

def box27686_30_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram673_left 0 0 1 10 (162912953984364) false).map Grid.toRows)
def box27686_30_gram674_left : Option (Grid 12) := box27686_30_gram674_leftRows.map Grid.ofRows
theorem box27686_30_gram674_left_eq : splitChild? row27686Orientation.signs box27686_30_gram673_left 0 0 1 10 (162912953984364) false = box27686_30_gram674_left := by decide +kernel

def box27686_30_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram673_left 0 0 1 10 (162912953984364) true).map Grid.toRows)
def box27686_30_gram674_right : Option (Grid 12) := box27686_30_gram674_rightRows.map Grid.ofRows
theorem box27686_30_gram674_right_eq : splitChild? row27686Orientation.signs box27686_30_gram673_left 0 0 1 10 (162912953984364) true = box27686_30_gram674_right := by decide +kernel

def box27686_30_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram674_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_30_gram675_run0 : Option (Grid 12) := box27686_30_gram675_run0Rows.map Grid.ofRows
theorem box27686_30_gram675_run0_eq : (box27686_30_gram674_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_30_gram675_run0 := by decide +kernel

theorem box27686_30_gram675_run : box27686_30_gram674_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_30_gram675_run0 :=
  box27686_30_gram675_run0_eq

def box27686_30_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram675_run0 0 0 3 7 (-1654642292265) false).map Grid.toRows)
def box27686_30_gram675_left : Option (Grid 12) := box27686_30_gram675_leftRows.map Grid.ofRows
theorem box27686_30_gram675_left_eq : splitChild? row27686Orientation.signs box27686_30_gram675_run0 0 0 3 7 (-1654642292265) false = box27686_30_gram675_left := by decide +kernel

def box27686_30_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram675_run0 0 0 3 7 (-1654642292265) true).map Grid.toRows)
def box27686_30_gram675_right : Option (Grid 12) := box27686_30_gram675_rightRows.map Grid.ofRows
theorem box27686_30_gram675_right_eq : splitChild? row27686Orientation.signs box27686_30_gram675_run0 0 0 3 7 (-1654642292265) true = box27686_30_gram675_right := by decide +kernel

theorem box27686_30_gram676_run : box27686_30_gram675_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram675_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram675_left

def box27686_30_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram675_left 0 0 1 7 (-97240534856991) false).map Grid.toRows)
def box27686_30_gram676_left : Option (Grid 12) := box27686_30_gram676_leftRows.map Grid.ofRows
theorem box27686_30_gram676_left_eq : splitChild? row27686Orientation.signs box27686_30_gram675_left 0 0 1 7 (-97240534856991) false = box27686_30_gram676_left := by decide +kernel

def box27686_30_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram675_left 0 0 1 7 (-97240534856991) true).map Grid.toRows)
def box27686_30_gram676_right : Option (Grid 12) := box27686_30_gram676_rightRows.map Grid.ofRows
theorem box27686_30_gram676_right_eq : splitChild? row27686Orientation.signs box27686_30_gram675_left 0 0 1 7 (-97240534856991) true = box27686_30_gram676_right := by decide +kernel

def box27686_30_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram676_left.bind (run row27686Orientation.signs 9 0x923091434371a941954132704375a4715471))).map Grid.toRows)
def box27686_30_gram677_run0 : Option (Grid 12) := box27686_30_gram677_run0Rows.map Grid.ofRows
theorem box27686_30_gram677_run0_eq : (box27686_30_gram676_left.bind (run row27686Orientation.signs 9 0x923091434371a941954132704375a4715471)) = box27686_30_gram677_run0 := by decide +kernel

theorem box27686_30_gram677_run : box27686_30_gram676_left.bind (run row27686Orientation.signs 9 0x923091434371a941954132704375a4715471) = box27686_30_gram677_run0 :=
  box27686_30_gram677_run0_eq

def box27686_30_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram677_run0 0 0 1 10 (141304104904575) false).map Grid.toRows)
def box27686_30_gram677_left : Option (Grid 12) := box27686_30_gram677_leftRows.map Grid.ofRows
theorem box27686_30_gram677_left_eq : splitChild? row27686Orientation.signs box27686_30_gram677_run0 0 0 1 10 (141304104904575) false = box27686_30_gram677_left := by decide +kernel

def box27686_30_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram677_run0 0 0 1 10 (141304104904575) true).map Grid.toRows)
def box27686_30_gram677_right : Option (Grid 12) := box27686_30_gram677_rightRows.map Grid.ofRows
theorem box27686_30_gram677_right_eq : splitChild? row27686Orientation.signs box27686_30_gram677_run0 0 0 1 10 (141304104904575) true = box27686_30_gram677_right := by decide +kernel

theorem box27686_30_gram678_run : box27686_30_gram677_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram677_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram677_left

def box27686_30_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram677_left 0 0 3 7 (-13386241291612) false).map Grid.toRows)
def box27686_30_gram678_left : Option (Grid 12) := box27686_30_gram678_leftRows.map Grid.ofRows
theorem box27686_30_gram678_left_eq : splitChild? row27686Orientation.signs box27686_30_gram677_left 0 0 3 7 (-13386241291612) false = box27686_30_gram678_left := by decide +kernel

def box27686_30_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram677_left 0 0 3 7 (-13386241291612) true).map Grid.toRows)
def box27686_30_gram678_right : Option (Grid 12) := box27686_30_gram678_rightRows.map Grid.ofRows
theorem box27686_30_gram678_right_eq : splitChild? row27686Orientation.signs box27686_30_gram677_left 0 0 3 7 (-13386241291612) true = box27686_30_gram678_right := by decide +kernel

def box27686_30_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram677_right.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
def box27686_30_gram721_run0 : Option (Grid 12) := box27686_30_gram721_run0Rows.map Grid.ofRows
theorem box27686_30_gram721_run0_eq : (box27686_30_gram677_right.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_30_gram721_run0 := by decide +kernel

theorem box27686_30_gram721_run : box27686_30_gram677_right.bind (run row27686Orientation.signs 1 0x87a1) = box27686_30_gram721_run0 :=
  box27686_30_gram721_run0_eq

def box27686_30_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram721_run0 0 0 3 7 (-13386241291612) false).map Grid.toRows)
def box27686_30_gram721_left : Option (Grid 12) := box27686_30_gram721_leftRows.map Grid.ofRows
theorem box27686_30_gram721_left_eq : splitChild? row27686Orientation.signs box27686_30_gram721_run0 0 0 3 7 (-13386241291612) false = box27686_30_gram721_left := by decide +kernel

def box27686_30_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram721_run0 0 0 3 7 (-13386241291612) true).map Grid.toRows)
def box27686_30_gram721_right : Option (Grid 12) := box27686_30_gram721_rightRows.map Grid.ofRows
theorem box27686_30_gram721_right_eq : splitChild? row27686Orientation.signs box27686_30_gram721_run0 0 0 3 7 (-13386241291612) true = box27686_30_gram721_right := by decide +kernel

theorem box27686_30_gram741_run : box27686_30_gram721_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram721_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram721_right

def box27686_30_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram721_right 0 0 1 7 (-108467895340889) false).map Grid.toRows)
def box27686_30_gram741_left : Option (Grid 12) := box27686_30_gram741_leftRows.map Grid.ofRows
theorem box27686_30_gram741_left_eq : splitChild? row27686Orientation.signs box27686_30_gram721_right 0 0 1 7 (-108467895340889) false = box27686_30_gram741_left := by decide +kernel

def box27686_30_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram721_right 0 0 1 7 (-108467895340889) true).map Grid.toRows)
def box27686_30_gram741_right : Option (Grid 12) := box27686_30_gram741_rightRows.map Grid.ofRows
theorem box27686_30_gram741_right_eq : splitChild? row27686Orientation.signs box27686_30_gram721_right 0 0 1 7 (-108467895340889) true = box27686_30_gram741_right := by decide +kernel

def box27686_30_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram676_right.bind (run row27686Orientation.signs 8 0x9230a94195413270437575a1a4715471))).map Grid.toRows)
def box27686_30_gram764_run0 : Option (Grid 12) := box27686_30_gram764_run0Rows.map Grid.ofRows
theorem box27686_30_gram764_run0_eq : (box27686_30_gram676_right.bind (run row27686Orientation.signs 8 0x9230a94195413270437575a1a4715471)) = box27686_30_gram764_run0 := by decide +kernel

theorem box27686_30_gram764_run : box27686_30_gram676_right.bind (run row27686Orientation.signs 8 0x9230a94195413270437575a1a4715471) = box27686_30_gram764_run0 :=
  box27686_30_gram764_run0_eq

def box27686_30_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram764_run0 0 0 1 10 (141304104904575) false).map Grid.toRows)
def box27686_30_gram764_left : Option (Grid 12) := box27686_30_gram764_leftRows.map Grid.ofRows
theorem box27686_30_gram764_left_eq : splitChild? row27686Orientation.signs box27686_30_gram764_run0 0 0 1 10 (141304104904575) false = box27686_30_gram764_left := by decide +kernel

def box27686_30_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram764_run0 0 0 1 10 (141304104904575) true).map Grid.toRows)
def box27686_30_gram764_right : Option (Grid 12) := box27686_30_gram764_rightRows.map Grid.ofRows
theorem box27686_30_gram764_right_eq : splitChild? row27686Orientation.signs box27686_30_gram764_run0 0 0 1 10 (141304104904575) true = box27686_30_gram764_right := by decide +kernel

def box27686_30_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram764_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_30_gram765_run0 : Option (Grid 12) := box27686_30_gram765_run0Rows.map Grid.ofRows
theorem box27686_30_gram765_run0_eq : (box27686_30_gram764_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_30_gram765_run0 := by decide +kernel

theorem box27686_30_gram765_run : box27686_30_gram764_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_30_gram765_run0 :=
  box27686_30_gram765_run0_eq

def box27686_30_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram765_run0 0 0 3 7 (-13386241291612) false).map Grid.toRows)
def box27686_30_gram765_left : Option (Grid 12) := box27686_30_gram765_leftRows.map Grid.ofRows
theorem box27686_30_gram765_left_eq : splitChild? row27686Orientation.signs box27686_30_gram765_run0 0 0 3 7 (-13386241291612) false = box27686_30_gram765_left := by decide +kernel

def box27686_30_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram765_run0 0 0 3 7 (-13386241291612) true).map Grid.toRows)
def box27686_30_gram765_right : Option (Grid 12) := box27686_30_gram765_rightRows.map Grid.ofRows
theorem box27686_30_gram765_right_eq : splitChild? row27686Orientation.signs box27686_30_gram765_run0 0 0 3 7 (-13386241291612) true = box27686_30_gram765_right := by decide +kernel

def box27686_30_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram765_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
def box27686_30_gram766_run0 : Option (Grid 12) := box27686_30_gram766_run0Rows.map Grid.ofRows
theorem box27686_30_gram766_run0_eq : (box27686_30_gram765_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_30_gram766_run0 := by decide +kernel

theorem box27686_30_gram766_run : box27686_30_gram765_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_30_gram766_run0 :=
  box27686_30_gram766_run0_eq

def box27686_30_gram766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram766_run0 0 0 1 7 (-86013174373093) false).map Grid.toRows)
def box27686_30_gram766_left : Option (Grid 12) := box27686_30_gram766_leftRows.map Grid.ofRows
theorem box27686_30_gram766_left_eq : splitChild? row27686Orientation.signs box27686_30_gram766_run0 0 0 1 7 (-86013174373093) false = box27686_30_gram766_left := by decide +kernel

def box27686_30_gram766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram766_run0 0 0 1 7 (-86013174373093) true).map Grid.toRows)
def box27686_30_gram766_right : Option (Grid 12) := box27686_30_gram766_rightRows.map Grid.ofRows
theorem box27686_30_gram766_right_eq : splitChild? row27686Orientation.signs box27686_30_gram766_run0 0 0 1 7 (-86013174373093) true = box27686_30_gram766_right := by decide +kernel

theorem box27686_30_gram797_run : box27686_30_gram765_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram765_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram765_right

def box27686_30_gram797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram765_right 0 0 1 7 (-86013174373093) false).map Grid.toRows)
def box27686_30_gram797_left : Option (Grid 12) := box27686_30_gram797_leftRows.map Grid.ofRows
theorem box27686_30_gram797_left_eq : splitChild? row27686Orientation.signs box27686_30_gram765_right 0 0 1 7 (-86013174373093) false = box27686_30_gram797_left := by decide +kernel

def box27686_30_gram797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram765_right 0 0 1 7 (-86013174373093) true).map Grid.toRows)
def box27686_30_gram797_right : Option (Grid 12) := box27686_30_gram797_rightRows.map Grid.ofRows
theorem box27686_30_gram797_right_eq : splitChild? row27686Orientation.signs box27686_30_gram765_right 0 0 1 7 (-86013174373093) true = box27686_30_gram797_right := by decide +kernel

theorem box27686_30_gram828_run : box27686_30_gram764_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram764_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram764_right

def box27686_30_gram828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram764_right 0 0 3 7 (-13386241291612) false).map Grid.toRows)
def box27686_30_gram828_left : Option (Grid 12) := box27686_30_gram828_leftRows.map Grid.ofRows
theorem box27686_30_gram828_left_eq : splitChild? row27686Orientation.signs box27686_30_gram764_right 0 0 3 7 (-13386241291612) false = box27686_30_gram828_left := by decide +kernel

def box27686_30_gram828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram764_right 0 0 3 7 (-13386241291612) true).map Grid.toRows)
def box27686_30_gram828_right : Option (Grid 12) := box27686_30_gram828_rightRows.map Grid.ofRows
theorem box27686_30_gram828_right_eq : splitChild? row27686Orientation.signs box27686_30_gram764_right 0 0 3 7 (-13386241291612) true = box27686_30_gram828_right := by decide +kernel

theorem box27686_30_gram851_run : box27686_30_gram675_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram675_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram675_right

def box27686_30_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram675_right 0 0 1 7 (-97240534856991) false).map Grid.toRows)
def box27686_30_gram851_left : Option (Grid 12) := box27686_30_gram851_leftRows.map Grid.ofRows
theorem box27686_30_gram851_left_eq : splitChild? row27686Orientation.signs box27686_30_gram675_right 0 0 1 7 (-97240534856991) false = box27686_30_gram851_left := by decide +kernel

def box27686_30_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram675_right 0 0 1 7 (-97240534856991) true).map Grid.toRows)
def box27686_30_gram851_right : Option (Grid 12) := box27686_30_gram851_rightRows.map Grid.ofRows
theorem box27686_30_gram851_right_eq : splitChild? row27686Orientation.signs box27686_30_gram675_right 0 0 1 7 (-97240534856991) true = box27686_30_gram851_right := by decide +kernel

def box27686_30_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram851_left.bind (run row27686Orientation.signs 2 0x43755471))).map Grid.toRows)
def box27686_30_gram852_run0 : Option (Grid 12) := box27686_30_gram852_run0Rows.map Grid.ofRows
theorem box27686_30_gram852_run0_eq : (box27686_30_gram851_left.bind (run row27686Orientation.signs 2 0x43755471)) = box27686_30_gram852_run0 := by decide +kernel

theorem box27686_30_gram852_run : box27686_30_gram851_left.bind (run row27686Orientation.signs 2 0x43755471) = box27686_30_gram852_run0 :=
  box27686_30_gram852_run0_eq

def box27686_30_gram852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram852_run0 0 0 1 10 (141304104904575) false).map Grid.toRows)
def box27686_30_gram852_left : Option (Grid 12) := box27686_30_gram852_leftRows.map Grid.ofRows
theorem box27686_30_gram852_left_eq : splitChild? row27686Orientation.signs box27686_30_gram852_run0 0 0 1 10 (141304104904575) false = box27686_30_gram852_left := by decide +kernel

def box27686_30_gram852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram852_run0 0 0 1 10 (141304104904575) true).map Grid.toRows)
def box27686_30_gram852_right : Option (Grid 12) := box27686_30_gram852_rightRows.map Grid.ofRows
theorem box27686_30_gram852_right_eq : splitChild? row27686Orientation.signs box27686_30_gram852_run0 0 0 1 10 (141304104904575) true = box27686_30_gram852_right := by decide +kernel

def box27686_30_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram852_right.bind (run row27686Orientation.signs 1 0x9541))).map Grid.toRows)
def box27686_30_gram880_run0 : Option (Grid 12) := box27686_30_gram880_run0Rows.map Grid.ofRows
theorem box27686_30_gram880_run0_eq : (box27686_30_gram852_right.bind (run row27686Orientation.signs 1 0x9541)) = box27686_30_gram880_run0 := by decide +kernel

theorem box27686_30_gram880_run : box27686_30_gram852_right.bind (run row27686Orientation.signs 1 0x9541) = box27686_30_gram880_run0 :=
  box27686_30_gram880_run0_eq

def box27686_30_gram880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram880_run0 0 0 3 7 (10076956707081) false).map Grid.toRows)
def box27686_30_gram880_left : Option (Grid 12) := box27686_30_gram880_leftRows.map Grid.ofRows
theorem box27686_30_gram880_left_eq : splitChild? row27686Orientation.signs box27686_30_gram880_run0 0 0 3 7 (10076956707081) false = box27686_30_gram880_left := by decide +kernel

def box27686_30_gram880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram880_run0 0 0 3 7 (10076956707081) true).map Grid.toRows)
def box27686_30_gram880_right : Option (Grid 12) := box27686_30_gram880_rightRows.map Grid.ofRows
theorem box27686_30_gram880_right_eq : splitChild? row27686Orientation.signs box27686_30_gram880_run0 0 0 3 7 (10076956707081) true = box27686_30_gram880_right := by decide +kernel

def box27686_30_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram851_right.bind (run row27686Orientation.signs 5 0x9230327043a7a471a371))).map Grid.toRows)
def box27686_30_gram919_run0 : Option (Grid 12) := box27686_30_gram919_run0Rows.map Grid.ofRows
theorem box27686_30_gram919_run0_eq : (box27686_30_gram851_right.bind (run row27686Orientation.signs 5 0x9230327043a7a471a371)) = box27686_30_gram919_run0 := by decide +kernel

theorem box27686_30_gram919_run : box27686_30_gram851_right.bind (run row27686Orientation.signs 5 0x9230327043a7a471a371) = box27686_30_gram919_run0 :=
  box27686_30_gram919_run0_eq

def box27686_30_gram919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram919_run0 0 0 1 10 (141304104904575) false).map Grid.toRows)
def box27686_30_gram919_left : Option (Grid 12) := box27686_30_gram919_leftRows.map Grid.ofRows
theorem box27686_30_gram919_left_eq : splitChild? row27686Orientation.signs box27686_30_gram919_run0 0 0 1 10 (141304104904575) false = box27686_30_gram919_left := by decide +kernel

def box27686_30_gram919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram919_run0 0 0 1 10 (141304104904575) true).map Grid.toRows)
def box27686_30_gram919_right : Option (Grid 12) := box27686_30_gram919_rightRows.map Grid.ofRows
theorem box27686_30_gram919_right_eq : splitChild? row27686Orientation.signs box27686_30_gram919_run0 0 0 1 10 (141304104904575) true = box27686_30_gram919_right := by decide +kernel

def box27686_30_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram919_left.bind (run row27686Orientation.signs 3 0x95415471a941))).map Grid.toRows)
def box27686_30_gram920_run0 : Option (Grid 12) := box27686_30_gram920_run0Rows.map Grid.ofRows
theorem box27686_30_gram920_run0_eq : (box27686_30_gram919_left.bind (run row27686Orientation.signs 3 0x95415471a941)) = box27686_30_gram920_run0 := by decide +kernel

theorem box27686_30_gram920_run : box27686_30_gram919_left.bind (run row27686Orientation.signs 3 0x95415471a941) = box27686_30_gram920_run0 :=
  box27686_30_gram920_run0_eq

def box27686_30_gram920_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram920_run0 0 0 3 7 (10076956707081) false).map Grid.toRows)
def box27686_30_gram920_left : Option (Grid 12) := box27686_30_gram920_leftRows.map Grid.ofRows
theorem box27686_30_gram920_left_eq : splitChild? row27686Orientation.signs box27686_30_gram920_run0 0 0 3 7 (10076956707081) false = box27686_30_gram920_left := by decide +kernel

def box27686_30_gram920_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram920_run0 0 0 3 7 (10076956707081) true).map Grid.toRows)
def box27686_30_gram920_right : Option (Grid 12) := box27686_30_gram920_rightRows.map Grid.ofRows
theorem box27686_30_gram920_right_eq : splitChild? row27686Orientation.signs box27686_30_gram920_run0 0 0 3 7 (10076956707081) true = box27686_30_gram920_right := by decide +kernel

theorem box27686_30_gram921_run : box27686_30_gram920_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram920_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram920_left

def box27686_30_gram921_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram920_left 0 0 1 7 (-86013174373093) false).map Grid.toRows)
def box27686_30_gram921_left : Option (Grid 12) := box27686_30_gram921_leftRows.map Grid.ofRows
theorem box27686_30_gram921_left_eq : splitChild? row27686Orientation.signs box27686_30_gram920_left 0 0 1 7 (-86013174373093) false = box27686_30_gram921_left := by decide +kernel

def box27686_30_gram921_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram920_left 0 0 1 7 (-86013174373093) true).map Grid.toRows)
def box27686_30_gram921_right : Option (Grid 12) := box27686_30_gram921_rightRows.map Grid.ofRows
theorem box27686_30_gram921_right_eq : splitChild? row27686Orientation.signs box27686_30_gram920_left 0 0 1 7 (-86013174373093) true = box27686_30_gram921_right := by decide +kernel

theorem box27686_30_gram948_run : box27686_30_gram920_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram920_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram920_right

def box27686_30_gram948_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram920_right 0 0 1 7 (-86013174373093) false).map Grid.toRows)
def box27686_30_gram948_left : Option (Grid 12) := box27686_30_gram948_leftRows.map Grid.ofRows
theorem box27686_30_gram948_left_eq : splitChild? row27686Orientation.signs box27686_30_gram920_right 0 0 1 7 (-86013174373093) false = box27686_30_gram948_left := by decide +kernel

def box27686_30_gram948_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram920_right 0 0 1 7 (-86013174373093) true).map Grid.toRows)
def box27686_30_gram948_right : Option (Grid 12) := box27686_30_gram948_rightRows.map Grid.ofRows
theorem box27686_30_gram948_right_eq : splitChild? row27686Orientation.signs box27686_30_gram920_right 0 0 1 7 (-86013174373093) true = box27686_30_gram948_right := by decide +kernel

def box27686_30_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram919_right.bind (run row27686Orientation.signs 4 0x954154a1a471a931))).map Grid.toRows)
def box27686_30_gram971_run0 : Option (Grid 12) := box27686_30_gram971_run0Rows.map Grid.ofRows
theorem box27686_30_gram971_run0_eq : (box27686_30_gram919_right.bind (run row27686Orientation.signs 4 0x954154a1a471a931)) = box27686_30_gram971_run0 := by decide +kernel

theorem box27686_30_gram971_run : box27686_30_gram919_right.bind (run row27686Orientation.signs 4 0x954154a1a471a931) = box27686_30_gram971_run0 :=
  box27686_30_gram971_run0_eq

def box27686_30_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram971_run0 0 0 3 7 (10076956707081) false).map Grid.toRows)
def box27686_30_gram971_left : Option (Grid 12) := box27686_30_gram971_leftRows.map Grid.ofRows
theorem box27686_30_gram971_left_eq : splitChild? row27686Orientation.signs box27686_30_gram971_run0 0 0 3 7 (10076956707081) false = box27686_30_gram971_left := by decide +kernel

def box27686_30_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram971_run0 0 0 3 7 (10076956707081) true).map Grid.toRows)
def box27686_30_gram971_right : Option (Grid 12) := box27686_30_gram971_rightRows.map Grid.ofRows
theorem box27686_30_gram971_right_eq : splitChild? row27686Orientation.signs box27686_30_gram971_run0 0 0 3 7 (10076956707081) true = box27686_30_gram971_right := by decide +kernel

theorem box27686_30_gram972_run : box27686_30_gram971_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram971_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram971_left

def box27686_30_gram972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram971_left 0 0 1 7 (-86013174373093) false).map Grid.toRows)
def box27686_30_gram972_left : Option (Grid 12) := box27686_30_gram972_leftRows.map Grid.ofRows
theorem box27686_30_gram972_left_eq : splitChild? row27686Orientation.signs box27686_30_gram971_left 0 0 1 7 (-86013174373093) false = box27686_30_gram972_left := by decide +kernel

def box27686_30_gram972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram971_left 0 0 1 7 (-86013174373093) true).map Grid.toRows)
def box27686_30_gram972_right : Option (Grid 12) := box27686_30_gram972_rightRows.map Grid.ofRows
theorem box27686_30_gram972_right_eq : splitChild? row27686Orientation.signs box27686_30_gram971_left 0 0 1 7 (-86013174373093) true = box27686_30_gram972_right := by decide +kernel

def box27686_30_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram971_right.bind (run row27686Orientation.signs 3 0x87a3a3414371))).map Grid.toRows)
def box27686_30_gram991_run0 : Option (Grid 12) := box27686_30_gram991_run0Rows.map Grid.ofRows
theorem box27686_30_gram991_run0_eq : (box27686_30_gram971_right.bind (run row27686Orientation.signs 3 0x87a3a3414371)) = box27686_30_gram991_run0 := by decide +kernel

theorem box27686_30_gram991_run : box27686_30_gram971_right.bind (run row27686Orientation.signs 3 0x87a3a3414371) = box27686_30_gram991_run0 :=
  box27686_30_gram991_run0_eq

def box27686_30_gram991_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram991_run0 0 0 1 7 (-86013174373093) false).map Grid.toRows)
def box27686_30_gram991_left : Option (Grid 12) := box27686_30_gram991_leftRows.map Grid.ofRows
theorem box27686_30_gram991_left_eq : splitChild? row27686Orientation.signs box27686_30_gram991_run0 0 0 1 7 (-86013174373093) false = box27686_30_gram991_left := by decide +kernel

def box27686_30_gram991_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram991_run0 0 0 1 7 (-86013174373093) true).map Grid.toRows)
def box27686_30_gram991_right : Option (Grid 12) := box27686_30_gram991_rightRows.map Grid.ofRows
theorem box27686_30_gram991_right_eq : splitChild? row27686Orientation.signs box27686_30_gram991_run0 0 0 1 7 (-86013174373093) true = box27686_30_gram991_right := by decide +kernel

def box27686_30_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram673_right.bind (run row27686Orientation.signs 1 0xa173))).map Grid.toRows)
def box27686_30_gram1019_run0 : Option (Grid 12) := box27686_30_gram1019_run0Rows.map Grid.ofRows
theorem box27686_30_gram1019_run0_eq : (box27686_30_gram673_right.bind (run row27686Orientation.signs 1 0xa173)) = box27686_30_gram1019_run0 := by decide +kernel

theorem box27686_30_gram1019_run : box27686_30_gram673_right.bind (run row27686Orientation.signs 1 0xa173) = box27686_30_gram1019_run0 :=
  box27686_30_gram1019_run0_eq

def box27686_30_gram1019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1019_run0 0 0 1 10 (147392773052537) false).map Grid.toRows)
def box27686_30_gram1019_left : Option (Grid 12) := box27686_30_gram1019_leftRows.map Grid.ofRows
theorem box27686_30_gram1019_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1019_run0 0 0 1 10 (147392773052537) false = box27686_30_gram1019_left := by decide +kernel

def box27686_30_gram1019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1019_run0 0 0 1 10 (147392773052537) true).map Grid.toRows)
def box27686_30_gram1019_right : Option (Grid 12) := box27686_30_gram1019_rightRows.map Grid.ofRows
theorem box27686_30_gram1019_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1019_run0 0 0 1 10 (147392773052537) true = box27686_30_gram1019_right := by decide +kernel

theorem box27686_30_gram1020_run : box27686_30_gram1019_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1019_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1019_left

def box27686_30_gram1020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1019_left 0 0 3 7 (-1654642292265) false).map Grid.toRows)
def box27686_30_gram1020_left : Option (Grid 12) := box27686_30_gram1020_leftRows.map Grid.ofRows
theorem box27686_30_gram1020_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1019_left 0 0 3 7 (-1654642292265) false = box27686_30_gram1020_left := by decide +kernel

def box27686_30_gram1020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1019_left 0 0 3 7 (-1654642292265) true).map Grid.toRows)
def box27686_30_gram1020_right : Option (Grid 12) := box27686_30_gram1020_rightRows.map Grid.ofRows
theorem box27686_30_gram1020_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1019_left 0 0 3 7 (-1654642292265) true = box27686_30_gram1020_right := by decide +kernel

def box27686_30_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1020_left.bind (run row27686Orientation.signs 23 0x75a121732130321021732130321021732130321021732130321021732130321021733270213075a3703270313270))).map Grid.toRows)
def box27686_30_gram1021_run0 : Option (Grid 12) := box27686_30_gram1021_run0Rows.map Grid.ofRows
theorem box27686_30_gram1021_run0_eq : (box27686_30_gram1020_left.bind (run row27686Orientation.signs 23 0x75a121732130321021732130321021732130321021732130321021732130321021733270213075a3703270313270)) = box27686_30_gram1021_run0 := by decide +kernel

theorem box27686_30_gram1021_run : box27686_30_gram1020_left.bind (run row27686Orientation.signs 23 0x75a121732130321021732130321021732130321021732130321021732130321021733270213075a3703270313270) = box27686_30_gram1021_run0 :=
  box27686_30_gram1021_run0_eq

def box27686_30_gram1021_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1021_run0 0 0 1 7 (-53368073896238) false).map Grid.toRows)
def box27686_30_gram1021_left : Option (Grid 12) := box27686_30_gram1021_leftRows.map Grid.ofRows
theorem box27686_30_gram1021_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1021_run0 0 0 1 7 (-53368073896238) false = box27686_30_gram1021_left := by decide +kernel

def box27686_30_gram1021_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1021_run0 0 0 1 7 (-53368073896238) true).map Grid.toRows)
def box27686_30_gram1021_right : Option (Grid 12) := box27686_30_gram1021_rightRows.map Grid.ofRows
theorem box27686_30_gram1021_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1021_run0 0 0 1 7 (-53368073896238) true = box27686_30_gram1021_right := by decide +kernel

def box27686_30_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1021_left.bind (run row27686Orientation.signs 5 0x92304375637254715371))).map Grid.toRows)
def box27686_30_gram1022_run0 : Option (Grid 12) := box27686_30_gram1022_run0Rows.map Grid.ofRows
theorem box27686_30_gram1022_run0_eq : (box27686_30_gram1021_left.bind (run row27686Orientation.signs 5 0x92304375637254715371)) = box27686_30_gram1022_run0 := by decide +kernel

theorem box27686_30_gram1022_run : box27686_30_gram1021_left.bind (run row27686Orientation.signs 5 0x92304375637254715371) = box27686_30_gram1022_run0 :=
  box27686_30_gram1022_run0_eq

def box27686_30_gram1022_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1022_run0 0 0 1 10 (133544014438662) false).map Grid.toRows)
def box27686_30_gram1022_left : Option (Grid 12) := box27686_30_gram1022_leftRows.map Grid.ofRows
theorem box27686_30_gram1022_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1022_run0 0 0 1 10 (133544014438662) false = box27686_30_gram1022_left := by decide +kernel

def box27686_30_gram1022_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1022_run0 0 0 1 10 (133544014438662) true).map Grid.toRows)
def box27686_30_gram1022_right : Option (Grid 12) := box27686_30_gram1022_rightRows.map Grid.ofRows
theorem box27686_30_gram1022_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1022_run0 0 0 1 10 (133544014438662) true = box27686_30_gram1022_right := by decide +kernel

def box27686_30_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1022_left.bind (run row27686Orientation.signs 2 0x54a1a471))).map Grid.toRows)
def box27686_30_gram1023_run0 : Option (Grid 12) := box27686_30_gram1023_run0Rows.map Grid.ofRows
theorem box27686_30_gram1023_run0_eq : (box27686_30_gram1022_left.bind (run row27686Orientation.signs 2 0x54a1a471)) = box27686_30_gram1023_run0 := by decide +kernel

theorem box27686_30_gram1023_run : box27686_30_gram1022_left.bind (run row27686Orientation.signs 2 0x54a1a471) = box27686_30_gram1023_run0 :=
  box27686_30_gram1023_run0_eq

def box27686_30_gram1023_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1023_run0 0 0 3 7 (-13386241291612) false).map Grid.toRows)
def box27686_30_gram1023_left : Option (Grid 12) := box27686_30_gram1023_leftRows.map Grid.ofRows
theorem box27686_30_gram1023_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1023_run0 0 0 3 7 (-13386241291612) false = box27686_30_gram1023_left := by decide +kernel

def box27686_30_gram1023_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1023_run0 0 0 3 7 (-13386241291612) true).map Grid.toRows)
def box27686_30_gram1023_right : Option (Grid 12) := box27686_30_gram1023_rightRows.map Grid.ofRows
theorem box27686_30_gram1023_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1023_run0 0 0 3 7 (-13386241291612) true = box27686_30_gram1023_right := by decide +kernel

def box27686_30_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1023_right.bind (run row27686Orientation.signs 12 0x217321303210217321303210957421732130321021739731))).map Grid.toRows)
def box27686_30_gram1031_run0 : Option (Grid 12) := box27686_30_gram1031_run0Rows.map Grid.ofRows
theorem box27686_30_gram1031_run0_eq : (box27686_30_gram1023_right.bind (run row27686Orientation.signs 12 0x217321303210217321303210957421732130321021739731)) = box27686_30_gram1031_run0 := by decide +kernel

theorem box27686_30_gram1031_run : box27686_30_gram1023_right.bind (run row27686Orientation.signs 12 0x217321303210217321303210957421732130321021739731) = box27686_30_gram1031_run0 :=
  box27686_30_gram1031_run0_eq

def box27686_30_gram1031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1031_run0 0 0 1 7 (-64076943892717) false).map Grid.toRows)
def box27686_30_gram1031_left : Option (Grid 12) := box27686_30_gram1031_leftRows.map Grid.ofRows
theorem box27686_30_gram1031_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1031_run0 0 0 1 7 (-64076943892717) false = box27686_30_gram1031_left := by decide +kernel

def box27686_30_gram1031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1031_run0 0 0 1 7 (-64076943892717) true).map Grid.toRows)
def box27686_30_gram1031_right : Option (Grid 12) := box27686_30_gram1031_rightRows.map Grid.ofRows
theorem box27686_30_gram1031_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1031_run0 0 0 1 7 (-64076943892717) true = box27686_30_gram1031_right := by decide +kernel

def box27686_30_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1020_right.bind (run row27686Orientation.signs 3 0x327070327031))).map Grid.toRows)
def box27686_30_gram1052_run0 : Option (Grid 12) := box27686_30_gram1052_run0Rows.map Grid.ofRows
theorem box27686_30_gram1052_run0_eq : (box27686_30_gram1020_right.bind (run row27686Orientation.signs 3 0x327070327031)) = box27686_30_gram1052_run0 := by decide +kernel

theorem box27686_30_gram1052_run : box27686_30_gram1020_right.bind (run row27686Orientation.signs 3 0x327070327031) = box27686_30_gram1052_run0 :=
  box27686_30_gram1052_run0_eq

def box27686_30_gram1052_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1052_run0 0 0 1 7 (-52331092921399) false).map Grid.toRows)
def box27686_30_gram1052_left : Option (Grid 12) := box27686_30_gram1052_leftRows.map Grid.ofRows
theorem box27686_30_gram1052_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1052_run0 0 0 1 7 (-52331092921399) false = box27686_30_gram1052_left := by decide +kernel

def box27686_30_gram1052_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1052_run0 0 0 1 7 (-52331092921399) true).map Grid.toRows)
def box27686_30_gram1052_right : Option (Grid 12) := box27686_30_gram1052_rightRows.map Grid.ofRows
theorem box27686_30_gram1052_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1052_run0 0 0 1 7 (-52331092921399) true = box27686_30_gram1052_right := by decide +kernel

def box27686_30_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1052_left.bind (run row27686Orientation.signs 5 0xa931923043a7a471a371))).map Grid.toRows)
def box27686_30_gram1053_run0 : Option (Grid 12) := box27686_30_gram1053_run0Rows.map Grid.ofRows
theorem box27686_30_gram1053_run0_eq : (box27686_30_gram1052_left.bind (run row27686Orientation.signs 5 0xa931923043a7a471a371)) = box27686_30_gram1053_run0 := by decide +kernel

theorem box27686_30_gram1053_run : box27686_30_gram1052_left.bind (run row27686Orientation.signs 5 0xa931923043a7a471a371) = box27686_30_gram1053_run0 :=
  box27686_30_gram1053_run0_eq

def box27686_30_gram1053_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1053_run0 0 0 1 10 (133544014438662) false).map Grid.toRows)
def box27686_30_gram1053_left : Option (Grid 12) := box27686_30_gram1053_leftRows.map Grid.ofRows
theorem box27686_30_gram1053_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1053_run0 0 0 1 10 (133544014438662) false = box27686_30_gram1053_left := by decide +kernel

def box27686_30_gram1053_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1053_run0 0 0 1 10 (133544014438662) true).map Grid.toRows)
def box27686_30_gram1053_right : Option (Grid 12) := box27686_30_gram1053_rightRows.map Grid.ofRows
theorem box27686_30_gram1053_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1053_run0 0 0 1 10 (133544014438662) true = box27686_30_gram1053_right := by decide +kernel

theorem box27686_30_gram1054_run : box27686_30_gram1053_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1053_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1053_left

def box27686_30_gram1054_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1053_left 0 0 3 7 (10076956707081) false).map Grid.toRows)
def box27686_30_gram1054_left : Option (Grid 12) := box27686_30_gram1054_leftRows.map Grid.ofRows
theorem box27686_30_gram1054_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1053_left 0 0 3 7 (10076956707081) false = box27686_30_gram1054_left := by decide +kernel

def box27686_30_gram1054_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1053_left 0 0 3 7 (10076956707081) true).map Grid.toRows)
def box27686_30_gram1054_right : Option (Grid 12) := box27686_30_gram1054_rightRows.map Grid.ofRows
theorem box27686_30_gram1054_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1053_left 0 0 3 7 (10076956707081) true = box27686_30_gram1054_right := by decide +kernel

def box27686_30_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1054_left.bind (run row27686Orientation.signs 9 0x213063203210217321303210217360727031))).map Grid.toRows)
def box27686_30_gram1055_run0 : Option (Grid 12) := box27686_30_gram1055_run0Rows.map Grid.ofRows
theorem box27686_30_gram1055_run0_eq : (box27686_30_gram1054_left.bind (run row27686Orientation.signs 9 0x213063203210217321303210217360727031)) = box27686_30_gram1055_run0 := by decide +kernel

theorem box27686_30_gram1055_run : box27686_30_gram1054_left.bind (run row27686Orientation.signs 9 0x213063203210217321303210217360727031) = box27686_30_gram1055_run0 :=
  box27686_30_gram1055_run0_eq

def box27686_30_gram1055_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1055_run0 0 0 1 7 (-63558453405297) false).map Grid.toRows)
def box27686_30_gram1055_left : Option (Grid 12) := box27686_30_gram1055_leftRows.map Grid.ofRows
theorem box27686_30_gram1055_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1055_run0 0 0 1 7 (-63558453405297) false = box27686_30_gram1055_left := by decide +kernel

def box27686_30_gram1055_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1055_run0 0 0 1 7 (-63558453405297) true).map Grid.toRows)
def box27686_30_gram1055_right : Option (Grid 12) := box27686_30_gram1055_rightRows.map Grid.ofRows
theorem box27686_30_gram1055_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1055_run0 0 0 1 7 (-63558453405297) true = box27686_30_gram1055_right := by decide +kernel

def box27686_30_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1054_right.bind (run row27686Orientation.signs 5 0x21303210217332102173))).map Grid.toRows)
def box27686_30_gram1072_run0 : Option (Grid 12) := box27686_30_gram1072_run0Rows.map Grid.ofRows
theorem box27686_30_gram1072_run0_eq : (box27686_30_gram1054_right.bind (run row27686Orientation.signs 5 0x21303210217332102173)) = box27686_30_gram1072_run0 := by decide +kernel

theorem box27686_30_gram1072_run : box27686_30_gram1054_right.bind (run row27686Orientation.signs 5 0x21303210217332102173) = box27686_30_gram1072_run0 :=
  box27686_30_gram1072_run0_eq

def box27686_30_gram1072_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1072_run0 0 0 1 7 (-63558453405297) false).map Grid.toRows)
def box27686_30_gram1072_left : Option (Grid 12) := box27686_30_gram1072_leftRows.map Grid.ofRows
theorem box27686_30_gram1072_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1072_run0 0 0 1 7 (-63558453405297) false = box27686_30_gram1072_left := by decide +kernel

def box27686_30_gram1072_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1072_run0 0 0 1 7 (-63558453405297) true).map Grid.toRows)
def box27686_30_gram1072_right : Option (Grid 12) := box27686_30_gram1072_rightRows.map Grid.ofRows
theorem box27686_30_gram1072_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1072_run0 0 0 1 7 (-63558453405297) true = box27686_30_gram1072_right := by decide +kernel

def box27686_30_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1053_right.bind (run row27686Orientation.signs 5 0x3210217387a175a12130))).map Grid.toRows)
def box27686_30_gram1091_run0 : Option (Grid 12) := box27686_30_gram1091_run0Rows.map Grid.ofRows
theorem box27686_30_gram1091_run0_eq : (box27686_30_gram1053_right.bind (run row27686Orientation.signs 5 0x3210217387a175a12130)) = box27686_30_gram1091_run0 := by decide +kernel

theorem box27686_30_gram1091_run : box27686_30_gram1053_right.bind (run row27686Orientation.signs 5 0x3210217387a175a12130) = box27686_30_gram1091_run0 :=
  box27686_30_gram1091_run0_eq

def box27686_30_gram1091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1091_run0 0 0 3 7 (10076956707081) false).map Grid.toRows)
def box27686_30_gram1091_left : Option (Grid 12) := box27686_30_gram1091_leftRows.map Grid.ofRows
theorem box27686_30_gram1091_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1091_run0 0 0 3 7 (10076956707081) false = box27686_30_gram1091_left := by decide +kernel

def box27686_30_gram1091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1091_run0 0 0 3 7 (10076956707081) true).map Grid.toRows)
def box27686_30_gram1091_right : Option (Grid 12) := box27686_30_gram1091_rightRows.map Grid.ofRows
theorem box27686_30_gram1091_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1091_run0 0 0 3 7 (10076956707081) true = box27686_30_gram1091_right := by decide +kernel

def box27686_30_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1091_right.bind (run row27686Orientation.signs 9 0x632032106052527321735031321021735371))).map Grid.toRows)
def box27686_30_gram1101_run0 : Option (Grid 12) := box27686_30_gram1101_run0Rows.map Grid.ofRows
theorem box27686_30_gram1101_run0_eq : (box27686_30_gram1091_right.bind (run row27686Orientation.signs 9 0x632032106052527321735031321021735371)) = box27686_30_gram1101_run0 := by decide +kernel

theorem box27686_30_gram1101_run : box27686_30_gram1091_right.bind (run row27686Orientation.signs 9 0x632032106052527321735031321021735371) = box27686_30_gram1101_run0 :=
  box27686_30_gram1101_run0_eq

def box27686_30_gram1101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1101_run0 0 0 1 7 (-63558453405297) false).map Grid.toRows)
def box27686_30_gram1101_left : Option (Grid 12) := box27686_30_gram1101_leftRows.map Grid.ofRows
theorem box27686_30_gram1101_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1101_run0 0 0 1 7 (-63558453405297) false = box27686_30_gram1101_left := by decide +kernel

def box27686_30_gram1101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1101_run0 0 0 1 7 (-63558453405297) true).map Grid.toRows)
def box27686_30_gram1101_right : Option (Grid 12) := box27686_30_gram1101_rightRows.map Grid.ofRows
theorem box27686_30_gram1101_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1101_run0 0 0 1 7 (-63558453405297) true = box27686_30_gram1101_right := by decide +kernel

def box27686_30_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1052_right.bind (run row27686Orientation.signs 11 0x6152527321737653537121303210217375a192302130))).map Grid.toRows)
def box27686_30_gram1120_run0 : Option (Grid 12) := box27686_30_gram1120_run0Rows.map Grid.ofRows
theorem box27686_30_gram1120_run0_eq : (box27686_30_gram1052_right.bind (run row27686Orientation.signs 11 0x6152527321737653537121303210217375a192302130)) = box27686_30_gram1120_run0 := by decide +kernel

theorem box27686_30_gram1120_run : box27686_30_gram1052_right.bind (run row27686Orientation.signs 11 0x6152527321737653537121303210217375a192302130) = box27686_30_gram1120_run0 :=
  box27686_30_gram1120_run0_eq

def box27686_30_gram1120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1120_run0 0 0 1 10 (133544014438662) false).map Grid.toRows)
def box27686_30_gram1120_left : Option (Grid 12) := box27686_30_gram1120_leftRows.map Grid.ofRows
theorem box27686_30_gram1120_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1120_run0 0 0 1 10 (133544014438662) false = box27686_30_gram1120_left := by decide +kernel

def box27686_30_gram1120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1120_run0 0 0 1 10 (133544014438662) true).map Grid.toRows)
def box27686_30_gram1120_right : Option (Grid 12) := box27686_30_gram1120_rightRows.map Grid.ofRows
theorem box27686_30_gram1120_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1120_run0 0 0 1 10 (133544014438662) true = box27686_30_gram1120_right := by decide +kernel

def box27686_30_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1120_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
def box27686_30_gram1121_run0 : Option (Grid 12) := box27686_30_gram1121_run0Rows.map Grid.ofRows
theorem box27686_30_gram1121_run0_eq : (box27686_30_gram1120_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_30_gram1121_run0 := by decide +kernel

theorem box27686_30_gram1121_run : box27686_30_gram1120_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_30_gram1121_run0 :=
  box27686_30_gram1121_run0_eq

def box27686_30_gram1121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1121_run0 0 0 3 7 (10076956707081) false).map Grid.toRows)
def box27686_30_gram1121_left : Option (Grid 12) := box27686_30_gram1121_leftRows.map Grid.ofRows
theorem box27686_30_gram1121_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1121_run0 0 0 3 7 (10076956707081) false = box27686_30_gram1121_left := by decide +kernel

def box27686_30_gram1121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1121_run0 0 0 3 7 (10076956707081) true).map Grid.toRows)
def box27686_30_gram1121_right : Option (Grid 12) := box27686_30_gram1121_rightRows.map Grid.ofRows
theorem box27686_30_gram1121_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1121_run0 0 0 3 7 (10076956707081) true = box27686_30_gram1121_right := by decide +kernel

theorem box27686_30_gram1152_run : box27686_30_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram0_right

def box27686_30_gram1152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram0_right 0 0 3 7 (115661347701200) false).map Grid.toRows)
def box27686_30_gram1152_left : Option (Grid 12) := box27686_30_gram1152_leftRows.map Grid.ofRows
theorem box27686_30_gram1152_left_eq : splitChild? row27686Orientation.signs box27686_30_gram0_right 0 0 3 7 (115661347701200) false = box27686_30_gram1152_left := by decide +kernel

def box27686_30_gram1152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram0_right 0 0 3 7 (115661347701200) true).map Grid.toRows)
def box27686_30_gram1152_right : Option (Grid 12) := box27686_30_gram1152_rightRows.map Grid.ofRows
theorem box27686_30_gram1152_right_eq : splitChild? row27686Orientation.signs box27686_30_gram0_right 0 0 3 7 (115661347701200) true = box27686_30_gram1152_right := by decide +kernel

theorem box27686_30_gram1153_run : box27686_30_gram1152_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1152_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1152_left

def box27686_30_gram1153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1152_left 0 0 1 10 (119695255824787) false).map Grid.toRows)
def box27686_30_gram1153_left : Option (Grid 12) := box27686_30_gram1153_leftRows.map Grid.ofRows
theorem box27686_30_gram1153_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1152_left 0 0 1 10 (119695255824787) false = box27686_30_gram1153_left := by decide +kernel

def box27686_30_gram1153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1152_left 0 0 1 10 (119695255824787) true).map Grid.toRows)
def box27686_30_gram1153_right : Option (Grid 12) := box27686_30_gram1153_rightRows.map Grid.ofRows
theorem box27686_30_gram1153_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1152_left 0 0 1 10 (119695255824787) true = box27686_30_gram1153_right := by decide +kernel

theorem box27686_30_gram1154_run : box27686_30_gram1153_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1153_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1153_left

def box27686_30_gram1154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1153_left 0 0 1 7 (-117497285419654) false).map Grid.toRows)
def box27686_30_gram1154_left : Option (Grid 12) := box27686_30_gram1154_leftRows.map Grid.ofRows
theorem box27686_30_gram1154_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1153_left 0 0 1 7 (-117497285419654) false = box27686_30_gram1154_left := by decide +kernel

def box27686_30_gram1154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1153_left 0 0 1 7 (-117497285419654) true).map Grid.toRows)
def box27686_30_gram1154_right : Option (Grid 12) := box27686_30_gram1154_rightRows.map Grid.ofRows
theorem box27686_30_gram1154_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1153_left 0 0 1 7 (-117497285419654) true = box27686_30_gram1154_right := by decide +kernel

theorem box27686_30_gram1190_run : box27686_30_gram1154_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1154_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1154_right

def box27686_30_gram1190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1154_right 0 0 3 7 (68734951703814) false).map Grid.toRows)
def box27686_30_gram1190_left : Option (Grid 12) := box27686_30_gram1190_leftRows.map Grid.ofRows
theorem box27686_30_gram1190_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1154_right 0 0 3 7 (68734951703814) false = box27686_30_gram1190_left := by decide +kernel

def box27686_30_gram1190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1154_right 0 0 3 7 (68734951703814) true).map Grid.toRows)
def box27686_30_gram1190_right : Option (Grid 12) := box27686_30_gram1190_rightRows.map Grid.ofRows
theorem box27686_30_gram1190_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1154_right 0 0 3 7 (68734951703814) true = box27686_30_gram1190_right := by decide +kernel

theorem box27686_30_gram1191_run : box27686_30_gram1190_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1190_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1190_left

def box27686_30_gram1191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1190_left 0 0 1 10 (74785813889194) false).map Grid.toRows)
def box27686_30_gram1191_left : Option (Grid 12) := box27686_30_gram1191_leftRows.map Grid.ofRows
theorem box27686_30_gram1191_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1190_left 0 0 1 10 (74785813889194) false = box27686_30_gram1191_left := by decide +kernel

def box27686_30_gram1191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1190_left 0 0 1 10 (74785813889194) true).map Grid.toRows)
def box27686_30_gram1191_right : Option (Grid 12) := box27686_30_gram1191_rightRows.map Grid.ofRows
theorem box27686_30_gram1191_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1190_left 0 0 1 10 (74785813889194) true = box27686_30_gram1191_right := by decide +kernel

theorem box27686_30_gram1192_run : box27686_30_gram1191_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1191_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1191_left

def box27686_30_gram1192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1191_left 0 0 1 7 (-73686828686628) false).map Grid.toRows)
def box27686_30_gram1192_left : Option (Grid 12) := box27686_30_gram1192_leftRows.map Grid.ofRows
theorem box27686_30_gram1192_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1191_left 0 0 1 7 (-73686828686628) false = box27686_30_gram1192_left := by decide +kernel

def box27686_30_gram1192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1191_left 0 0 1 7 (-73686828686628) true).map Grid.toRows)
def box27686_30_gram1192_right : Option (Grid 12) := box27686_30_gram1192_rightRows.map Grid.ofRows
theorem box27686_30_gram1192_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1191_left 0 0 1 7 (-73686828686628) true = box27686_30_gram1192_right := by decide +kernel

theorem box27686_30_gram1230_run : box27686_30_gram1192_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1192_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1192_right

def box27686_30_gram1230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1192_right 0 0 3 7 (45271753705121) false).map Grid.toRows)
def box27686_30_gram1230_left : Option (Grid 12) := box27686_30_gram1230_leftRows.map Grid.ofRows
theorem box27686_30_gram1230_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1192_right 0 0 3 7 (45271753705121) false = box27686_30_gram1230_left := by decide +kernel

def box27686_30_gram1230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1192_right 0 0 3 7 (45271753705121) true).map Grid.toRows)
def box27686_30_gram1230_right : Option (Grid 12) := box27686_30_gram1230_rightRows.map Grid.ofRows
theorem box27686_30_gram1230_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1192_right 0 0 3 7 (45271753705121) true = box27686_30_gram1230_right := by decide +kernel

theorem box27686_30_gram1231_run : box27686_30_gram1230_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1230_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1230_left

def box27686_30_gram1231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1230_left 0 0 1 10 (52331092921398) false).map Grid.toRows)
def box27686_30_gram1231_left : Option (Grid 12) := box27686_30_gram1231_leftRows.map Grid.ofRows
theorem box27686_30_gram1231_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1230_left 0 0 1 10 (52331092921398) false = box27686_30_gram1231_left := by decide +kernel

def box27686_30_gram1231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1230_left 0 0 1 10 (52331092921398) true).map Grid.toRows)
def box27686_30_gram1231_right : Option (Grid 12) := box27686_30_gram1231_rightRows.map Grid.ofRows
theorem box27686_30_gram1231_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1230_left 0 0 1 10 (52331092921398) true = box27686_30_gram1231_right := by decide +kernel

def box27686_30_gram1243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1231_right.bind (run row27686Orientation.signs 2 0x817387a1))).map Grid.toRows)
def box27686_30_gram1243_run0 : Option (Grid 12) := box27686_30_gram1243_run0Rows.map Grid.ofRows
theorem box27686_30_gram1243_run0_eq : (box27686_30_gram1231_right.bind (run row27686Orientation.signs 2 0x817387a1)) = box27686_30_gram1243_run0 := by decide +kernel

theorem box27686_30_gram1243_run : box27686_30_gram1231_right.bind (run row27686Orientation.signs 2 0x817387a1) = box27686_30_gram1243_run0 :=
  box27686_30_gram1243_run0_eq

def box27686_30_gram1243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1243_run0 0 0 1 7 (-51781600320115) false).map Grid.toRows)
def box27686_30_gram1243_left : Option (Grid 12) := box27686_30_gram1243_leftRows.map Grid.ofRows
theorem box27686_30_gram1243_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1243_run0 0 0 1 7 (-51781600320115) false = box27686_30_gram1243_left := by decide +kernel

def box27686_30_gram1243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1243_run0 0 0 1 7 (-51781600320115) true).map Grid.toRows)
def box27686_30_gram1243_right : Option (Grid 12) := box27686_30_gram1243_rightRows.map Grid.ofRows
theorem box27686_30_gram1243_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1243_run0 0 0 1 7 (-51781600320115) true = box27686_30_gram1243_right := by decide +kernel

theorem box27686_30_gram1262_run : box27686_30_gram1230_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1230_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1230_right

def box27686_30_gram1262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1230_right 0 0 1 10 (52331092921398) false).map Grid.toRows)
def box27686_30_gram1262_left : Option (Grid 12) := box27686_30_gram1262_leftRows.map Grid.ofRows
theorem box27686_30_gram1262_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1230_right 0 0 1 10 (52331092921398) false = box27686_30_gram1262_left := by decide +kernel

def box27686_30_gram1262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1230_right 0 0 1 10 (52331092921398) true).map Grid.toRows)
def box27686_30_gram1262_right : Option (Grid 12) := box27686_30_gram1262_rightRows.map Grid.ofRows
theorem box27686_30_gram1262_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1230_right 0 0 1 10 (52331092921398) true = box27686_30_gram1262_right := by decide +kernel

theorem box27686_30_gram1263_run : box27686_30_gram1262_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1262_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1262_left

def box27686_30_gram1263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1262_left 0 0 1 7 (-51781600320115) false).map Grid.toRows)
def box27686_30_gram1263_left : Option (Grid 12) := box27686_30_gram1263_leftRows.map Grid.ofRows
theorem box27686_30_gram1263_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1262_left 0 0 1 7 (-51781600320115) false = box27686_30_gram1263_left := by decide +kernel

def box27686_30_gram1263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1262_left 0 0 1 7 (-51781600320115) true).map Grid.toRows)
def box27686_30_gram1263_right : Option (Grid 12) := box27686_30_gram1263_rightRows.map Grid.ofRows
theorem box27686_30_gram1263_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1262_left 0 0 1 7 (-51781600320115) true = box27686_30_gram1263_right := by decide +kernel

def box27686_30_gram1265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1263_right.bind (run row27686Orientation.signs 2 0xa0717031))).map Grid.toRows)
def box27686_30_gram1265_run0 : Option (Grid 12) := box27686_30_gram1265_run0Rows.map Grid.ofRows
theorem box27686_30_gram1265_run0_eq : (box27686_30_gram1263_right.bind (run row27686Orientation.signs 2 0xa0717031)) = box27686_30_gram1265_run0 := by decide +kernel

theorem box27686_30_gram1265_run : box27686_30_gram1263_right.bind (run row27686Orientation.signs 2 0xa0717031) = box27686_30_gram1265_run0 :=
  box27686_30_gram1265_run0_eq

def box27686_30_gram1265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1265_run0 0 0 3 7 (57003352704467) false).map Grid.toRows)
def box27686_30_gram1265_left : Option (Grid 12) := box27686_30_gram1265_leftRows.map Grid.ofRows
theorem box27686_30_gram1265_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1265_run0 0 0 3 7 (57003352704467) false = box27686_30_gram1265_left := by decide +kernel

def box27686_30_gram1265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1265_run0 0 0 3 7 (57003352704467) true).map Grid.toRows)
def box27686_30_gram1265_right : Option (Grid 12) := box27686_30_gram1265_rightRows.map Grid.ofRows
theorem box27686_30_gram1265_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1265_run0 0 0 3 7 (57003352704467) true = box27686_30_gram1265_right := by decide +kernel

theorem box27686_30_gram1282_run : box27686_30_gram1262_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1262_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1262_right

def box27686_30_gram1282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1262_right 0 0 1 7 (-51781600320115) false).map Grid.toRows)
def box27686_30_gram1282_left : Option (Grid 12) := box27686_30_gram1282_leftRows.map Grid.ofRows
theorem box27686_30_gram1282_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1262_right 0 0 1 7 (-51781600320115) false = box27686_30_gram1282_left := by decide +kernel

def box27686_30_gram1282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1262_right 0 0 1 7 (-51781600320115) true).map Grid.toRows)
def box27686_30_gram1282_right : Option (Grid 12) := box27686_30_gram1282_rightRows.map Grid.ofRows
theorem box27686_30_gram1282_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1262_right 0 0 1 7 (-51781600320115) true = box27686_30_gram1282_right := by decide +kernel

theorem box27686_30_gram1286_run : box27686_30_gram1282_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1282_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1282_right

def box27686_30_gram1286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1282_right 0 0 3 7 (57003352704467) false).map Grid.toRows)
def box27686_30_gram1286_left : Option (Grid 12) := box27686_30_gram1286_leftRows.map Grid.ofRows
theorem box27686_30_gram1286_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1282_right 0 0 3 7 (57003352704467) false = box27686_30_gram1286_left := by decide +kernel

def box27686_30_gram1286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1282_right 0 0 3 7 (57003352704467) true).map Grid.toRows)
def box27686_30_gram1286_right : Option (Grid 12) := box27686_30_gram1286_rightRows.map Grid.ofRows
theorem box27686_30_gram1286_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1282_right 0 0 3 7 (57003352704467) true = box27686_30_gram1286_right := by decide +kernel

theorem box27686_30_gram1305_run : box27686_30_gram1191_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1191_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1191_right

def box27686_30_gram1305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1191_right 0 0 1 7 (-73686828686628) false).map Grid.toRows)
def box27686_30_gram1305_left : Option (Grid 12) := box27686_30_gram1305_leftRows.map Grid.ofRows
theorem box27686_30_gram1305_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1191_right 0 0 1 7 (-73686828686628) false = box27686_30_gram1305_left := by decide +kernel

def box27686_30_gram1305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1191_right 0 0 1 7 (-73686828686628) true).map Grid.toRows)
def box27686_30_gram1305_right : Option (Grid 12) := box27686_30_gram1305_rightRows.map Grid.ofRows
theorem box27686_30_gram1305_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1191_right 0 0 1 7 (-73686828686628) true = box27686_30_gram1305_right := by decide +kernel

theorem box27686_30_gram1306_run : box27686_30_gram1305_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1305_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1305_left

def box27686_30_gram1306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1305_left 0 0 3 7 (45271753705121) false).map Grid.toRows)
def box27686_30_gram1306_left : Option (Grid 12) := box27686_30_gram1306_leftRows.map Grid.ofRows
theorem box27686_30_gram1306_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1305_left 0 0 3 7 (45271753705121) false = box27686_30_gram1306_left := by decide +kernel

def box27686_30_gram1306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1305_left 0 0 3 7 (45271753705121) true).map Grid.toRows)
def box27686_30_gram1306_right : Option (Grid 12) := box27686_30_gram1306_rightRows.map Grid.ofRows
theorem box27686_30_gram1306_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1305_left 0 0 3 7 (45271753705121) true = box27686_30_gram1306_right := by decide +kernel

theorem box27686_30_gram1367_run : box27686_30_gram1305_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1305_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1305_right

def box27686_30_gram1367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1305_right 0 0 3 7 (45271753705121) false).map Grid.toRows)
def box27686_30_gram1367_left : Option (Grid 12) := box27686_30_gram1367_leftRows.map Grid.ofRows
theorem box27686_30_gram1367_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1305_right 0 0 3 7 (45271753705121) false = box27686_30_gram1367_left := by decide +kernel

def box27686_30_gram1367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1305_right 0 0 3 7 (45271753705121) true).map Grid.toRows)
def box27686_30_gram1367_right : Option (Grid 12) := box27686_30_gram1367_rightRows.map Grid.ofRows
theorem box27686_30_gram1367_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1305_right 0 0 3 7 (45271753705121) true = box27686_30_gram1367_right := by decide +kernel

theorem box27686_30_gram1368_run : box27686_30_gram1367_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1367_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1367_left

def box27686_30_gram1368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1367_left 0 0 1 10 (97240534856990) false).map Grid.toRows)
def box27686_30_gram1368_left : Option (Grid 12) := box27686_30_gram1368_leftRows.map Grid.ofRows
theorem box27686_30_gram1368_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1367_left 0 0 1 10 (97240534856990) false = box27686_30_gram1368_left := by decide +kernel

def box27686_30_gram1368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1367_left 0 0 1 10 (97240534856990) true).map Grid.toRows)
def box27686_30_gram1368_right : Option (Grid 12) := box27686_30_gram1368_rightRows.map Grid.ofRows
theorem box27686_30_gram1368_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1367_left 0 0 1 10 (97240534856990) true = box27686_30_gram1368_right := by decide +kernel

theorem box27686_30_gram1369_run : box27686_30_gram1368_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1368_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1368_left

def box27686_30_gram1369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1368_left 0 0 1 7 (-51781600320115) false).map Grid.toRows)
def box27686_30_gram1369_left : Option (Grid 12) := box27686_30_gram1369_leftRows.map Grid.ofRows
theorem box27686_30_gram1369_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1368_left 0 0 1 7 (-51781600320115) false = box27686_30_gram1369_left := by decide +kernel

def box27686_30_gram1369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1368_left 0 0 1 7 (-51781600320115) true).map Grid.toRows)
def box27686_30_gram1369_right : Option (Grid 12) := box27686_30_gram1369_rightRows.map Grid.ofRows
theorem box27686_30_gram1369_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1368_left 0 0 1 7 (-51781600320115) true = box27686_30_gram1369_right := by decide +kernel

def box27686_30_gram1381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1369_right.bind (run row27686Orientation.signs 12 0x21733210217332102130321021303210213087a375a1a371))).map Grid.toRows)
def box27686_30_gram1381_run0 : Option (Grid 12) := box27686_30_gram1381_run0Rows.map Grid.ofRows
theorem box27686_30_gram1381_run0_eq : (box27686_30_gram1369_right.bind (run row27686Orientation.signs 12 0x21733210217332102130321021303210213087a375a1a371)) = box27686_30_gram1381_run0 := by decide +kernel

theorem box27686_30_gram1381_run : box27686_30_gram1369_right.bind (run row27686Orientation.signs 12 0x21733210217332102130321021303210213087a375a1a371) = box27686_30_gram1381_run0 :=
  box27686_30_gram1381_run0_eq

def box27686_30_gram1381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1381_run0 0 0 3 7 (33540154705774) false).map Grid.toRows)
def box27686_30_gram1381_left : Option (Grid 12) := box27686_30_gram1381_leftRows.map Grid.ofRows
theorem box27686_30_gram1381_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1381_run0 0 0 3 7 (33540154705774) false = box27686_30_gram1381_left := by decide +kernel

def box27686_30_gram1381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1381_run0 0 0 3 7 (33540154705774) true).map Grid.toRows)
def box27686_30_gram1381_right : Option (Grid 12) := box27686_30_gram1381_rightRows.map Grid.ofRows
theorem box27686_30_gram1381_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1381_run0 0 0 3 7 (33540154705774) true = box27686_30_gram1381_right := by decide +kernel

theorem box27686_30_gram1398_run : box27686_30_gram1368_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1368_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1368_right

def box27686_30_gram1398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1368_right 0 0 1 7 (-51781600320115) false).map Grid.toRows)
def box27686_30_gram1398_left : Option (Grid 12) := box27686_30_gram1398_leftRows.map Grid.ofRows
theorem box27686_30_gram1398_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1368_right 0 0 1 7 (-51781600320115) false = box27686_30_gram1398_left := by decide +kernel

def box27686_30_gram1398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1368_right 0 0 1 7 (-51781600320115) true).map Grid.toRows)
def box27686_30_gram1398_right : Option (Grid 12) := box27686_30_gram1398_rightRows.map Grid.ofRows
theorem box27686_30_gram1398_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1368_right 0 0 1 7 (-51781600320115) true = box27686_30_gram1398_right := by decide +kernel

def box27686_30_gram1399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1398_left.bind (run row27686Orientation.signs 6 0x954143a7a4715471a3717031))).map Grid.toRows)
def box27686_30_gram1399_run0 : Option (Grid 12) := box27686_30_gram1399_run0Rows.map Grid.ofRows
theorem box27686_30_gram1399_run0_eq : (box27686_30_gram1398_left.bind (run row27686Orientation.signs 6 0x954143a7a4715471a3717031)) = box27686_30_gram1399_run0 := by decide +kernel

theorem box27686_30_gram1399_run : box27686_30_gram1398_left.bind (run row27686Orientation.signs 6 0x954143a7a4715471a3717031) = box27686_30_gram1399_run0 :=
  box27686_30_gram1399_run0_eq

def box27686_30_gram1399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1399_run0 0 0 3 7 (33540154705774) false).map Grid.toRows)
def box27686_30_gram1399_left : Option (Grid 12) := box27686_30_gram1399_leftRows.map Grid.ofRows
theorem box27686_30_gram1399_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1399_run0 0 0 3 7 (33540154705774) false = box27686_30_gram1399_left := by decide +kernel

def box27686_30_gram1399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1399_run0 0 0 3 7 (33540154705774) true).map Grid.toRows)
def box27686_30_gram1399_right : Option (Grid 12) := box27686_30_gram1399_rightRows.map Grid.ofRows
theorem box27686_30_gram1399_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1399_run0 0 0 3 7 (33540154705774) true = box27686_30_gram1399_right := by decide +kernel

def box27686_30_gram1424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1398_right.bind (run row27686Orientation.signs 14 0x21732130321021733210217332102173321021303210213032102130))).map Grid.toRows)
def box27686_30_gram1424_run0 : Option (Grid 12) := box27686_30_gram1424_run0Rows.map Grid.ofRows
theorem box27686_30_gram1424_run0_eq : (box27686_30_gram1398_right.bind (run row27686Orientation.signs 14 0x21732130321021733210217332102173321021303210213032102130)) = box27686_30_gram1424_run0 := by decide +kernel

theorem box27686_30_gram1424_run : box27686_30_gram1398_right.bind (run row27686Orientation.signs 14 0x21732130321021733210217332102173321021303210213032102130) = box27686_30_gram1424_run0 :=
  box27686_30_gram1424_run0_eq

def box27686_30_gram1424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1424_run0 0 0 3 7 (33540154705774) false).map Grid.toRows)
def box27686_30_gram1424_left : Option (Grid 12) := box27686_30_gram1424_leftRows.map Grid.ofRows
theorem box27686_30_gram1424_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1424_run0 0 0 3 7 (33540154705774) false = box27686_30_gram1424_left := by decide +kernel

def box27686_30_gram1424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1424_run0 0 0 3 7 (33540154705774) true).map Grid.toRows)
def box27686_30_gram1424_right : Option (Grid 12) := box27686_30_gram1424_rightRows.map Grid.ofRows
theorem box27686_30_gram1424_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1424_run0 0 0 3 7 (33540154705774) true = box27686_30_gram1424_right := by decide +kernel

theorem box27686_30_gram1451_run : box27686_30_gram1367_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1367_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1367_right

def box27686_30_gram1451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1367_right 0 0 1 10 (97240534856990) false).map Grid.toRows)
def box27686_30_gram1451_left : Option (Grid 12) := box27686_30_gram1451_leftRows.map Grid.ofRows
theorem box27686_30_gram1451_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1367_right 0 0 1 10 (97240534856990) false = box27686_30_gram1451_left := by decide +kernel

def box27686_30_gram1451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1367_right 0 0 1 10 (97240534856990) true).map Grid.toRows)
def box27686_30_gram1451_right : Option (Grid 12) := box27686_30_gram1451_rightRows.map Grid.ofRows
theorem box27686_30_gram1451_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1367_right 0 0 1 10 (97240534856990) true = box27686_30_gram1451_right := by decide +kernel

theorem box27686_30_gram1452_run : box27686_30_gram1451_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1451_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1451_left

def box27686_30_gram1452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1451_left 0 0 1 7 (-51781600320115) false).map Grid.toRows)
def box27686_30_gram1452_left : Option (Grid 12) := box27686_30_gram1452_leftRows.map Grid.ofRows
theorem box27686_30_gram1452_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1451_left 0 0 1 7 (-51781600320115) false = box27686_30_gram1452_left := by decide +kernel

def box27686_30_gram1452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1451_left 0 0 1 7 (-51781600320115) true).map Grid.toRows)
def box27686_30_gram1452_right : Option (Grid 12) := box27686_30_gram1452_rightRows.map Grid.ofRows
theorem box27686_30_gram1452_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1451_left 0 0 1 7 (-51781600320115) true = box27686_30_gram1452_right := by decide +kernel

theorem box27686_30_gram1464_run : box27686_30_gram1452_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1452_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1452_right

def box27686_30_gram1464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1452_right 0 0 3 7 (57003352704467) false).map Grid.toRows)
def box27686_30_gram1464_left : Option (Grid 12) := box27686_30_gram1464_leftRows.map Grid.ofRows
theorem box27686_30_gram1464_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1452_right 0 0 3 7 (57003352704467) false = box27686_30_gram1464_left := by decide +kernel

def box27686_30_gram1464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1452_right 0 0 3 7 (57003352704467) true).map Grid.toRows)
def box27686_30_gram1464_right : Option (Grid 12) := box27686_30_gram1464_rightRows.map Grid.ofRows
theorem box27686_30_gram1464_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1452_right 0 0 3 7 (57003352704467) true = box27686_30_gram1464_right := by decide +kernel

def box27686_30_gram1465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1464_left.bind (run row27686Orientation.signs 15 0x217321303210217321303210217321303210217321303210213032102130))).map Grid.toRows)
def box27686_30_gram1465_run0 : Option (Grid 12) := box27686_30_gram1465_run0Rows.map Grid.ofRows
theorem box27686_30_gram1465_run0_eq : (box27686_30_gram1464_left.bind (run row27686Orientation.signs 15 0x217321303210217321303210217321303210217321303210213032102130)) = box27686_30_gram1465_run0 := by decide +kernel

theorem box27686_30_gram1465_run : box27686_30_gram1464_left.bind (run row27686Orientation.signs 15 0x217321303210217321303210217321303210217321303210213032102130) = box27686_30_gram1465_run0 :=
  box27686_30_gram1465_run0_eq

def box27686_30_gram1465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1465_run0 0 0 1 10 (86013174373092) false).map Grid.toRows)
def box27686_30_gram1465_left : Option (Grid 12) := box27686_30_gram1465_leftRows.map Grid.ofRows
theorem box27686_30_gram1465_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1465_run0 0 0 1 10 (86013174373092) false = box27686_30_gram1465_left := by decide +kernel

def box27686_30_gram1465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1465_run0 0 0 1 10 (86013174373092) true).map Grid.toRows)
def box27686_30_gram1465_right : Option (Grid 12) := box27686_30_gram1465_rightRows.map Grid.ofRows
theorem box27686_30_gram1465_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1465_run0 0 0 1 10 (86013174373092) true = box27686_30_gram1465_right := by decide +kernel

def box27686_30_gram1480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1464_right.bind (run row27686Orientation.signs 3 0x637232707031))).map Grid.toRows)
def box27686_30_gram1480_run0 : Option (Grid 12) := box27686_30_gram1480_run0Rows.map Grid.ofRows
theorem box27686_30_gram1480_run0_eq : (box27686_30_gram1464_right.bind (run row27686Orientation.signs 3 0x637232707031)) = box27686_30_gram1480_run0 := by decide +kernel

theorem box27686_30_gram1480_run : box27686_30_gram1464_right.bind (run row27686Orientation.signs 3 0x637232707031) = box27686_30_gram1480_run0 :=
  box27686_30_gram1480_run0_eq

def box27686_30_gram1480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1480_run0 0 0 1 10 (86013174373092) false).map Grid.toRows)
def box27686_30_gram1480_left : Option (Grid 12) := box27686_30_gram1480_leftRows.map Grid.ofRows
theorem box27686_30_gram1480_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1480_run0 0 0 1 10 (86013174373092) false = box27686_30_gram1480_left := by decide +kernel

def box27686_30_gram1480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1480_run0 0 0 1 10 (86013174373092) true).map Grid.toRows)
def box27686_30_gram1480_right : Option (Grid 12) := box27686_30_gram1480_rightRows.map Grid.ofRows
theorem box27686_30_gram1480_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1480_run0 0 0 1 10 (86013174373092) true = box27686_30_gram1480_right := by decide +kernel

theorem box27686_30_gram1503_run : box27686_30_gram1451_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1451_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1451_right

def box27686_30_gram1503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1451_right 0 0 1 7 (-51781600320115) false).map Grid.toRows)
def box27686_30_gram1503_left : Option (Grid 12) := box27686_30_gram1503_leftRows.map Grid.ofRows
theorem box27686_30_gram1503_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1451_right 0 0 1 7 (-51781600320115) false = box27686_30_gram1503_left := by decide +kernel

def box27686_30_gram1503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1451_right 0 0 1 7 (-51781600320115) true).map Grid.toRows)
def box27686_30_gram1503_right : Option (Grid 12) := box27686_30_gram1503_rightRows.map Grid.ofRows
theorem box27686_30_gram1503_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1451_right 0 0 1 7 (-51781600320115) true = box27686_30_gram1503_right := by decide +kernel

def box27686_30_gram1504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1503_left.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
def box27686_30_gram1504_run0 : Option (Grid 12) := box27686_30_gram1504_run0Rows.map Grid.ofRows
theorem box27686_30_gram1504_run0_eq : (box27686_30_gram1503_left.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_30_gram1504_run0 := by decide +kernel

theorem box27686_30_gram1504_run : box27686_30_gram1503_left.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_30_gram1504_run0 :=
  box27686_30_gram1504_run0_eq

def box27686_30_gram1504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1504_run0 0 0 3 7 (57003352704467) false).map Grid.toRows)
def box27686_30_gram1504_left : Option (Grid 12) := box27686_30_gram1504_leftRows.map Grid.ofRows
theorem box27686_30_gram1504_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1504_run0 0 0 3 7 (57003352704467) false = box27686_30_gram1504_left := by decide +kernel

def box27686_30_gram1504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1504_run0 0 0 3 7 (57003352704467) true).map Grid.toRows)
def box27686_30_gram1504_right : Option (Grid 12) := box27686_30_gram1504_rightRows.map Grid.ofRows
theorem box27686_30_gram1504_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1504_run0 0 0 3 7 (57003352704467) true = box27686_30_gram1504_right := by decide +kernel

theorem box27686_30_gram1533_run : box27686_30_gram1503_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1503_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1503_right

def box27686_30_gram1533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1503_right 0 0 3 7 (57003352704467) false).map Grid.toRows)
def box27686_30_gram1533_left : Option (Grid 12) := box27686_30_gram1533_leftRows.map Grid.ofRows
theorem box27686_30_gram1533_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1503_right 0 0 3 7 (57003352704467) false = box27686_30_gram1533_left := by decide +kernel

def box27686_30_gram1533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1503_right 0 0 3 7 (57003352704467) true).map Grid.toRows)
def box27686_30_gram1533_right : Option (Grid 12) := box27686_30_gram1533_rightRows.map Grid.ofRows
theorem box27686_30_gram1533_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1503_right 0 0 3 7 (57003352704467) true = box27686_30_gram1533_right := by decide +kernel

def box27686_30_gram1534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1533_left.bind (run row27686Orientation.signs 14 0x21732130321021733210217332102173321021303210213087a3a371))).map Grid.toRows)
def box27686_30_gram1534_run0 : Option (Grid 12) := box27686_30_gram1534_run0Rows.map Grid.ofRows
theorem box27686_30_gram1534_run0_eq : (box27686_30_gram1533_left.bind (run row27686Orientation.signs 14 0x21732130321021733210217332102173321021303210213087a3a371)) = box27686_30_gram1534_run0 := by decide +kernel

theorem box27686_30_gram1534_run : box27686_30_gram1533_left.bind (run row27686Orientation.signs 14 0x21732130321021733210217332102173321021303210213087a3a371) = box27686_30_gram1534_run0 :=
  box27686_30_gram1534_run0_eq

def box27686_30_gram1534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1534_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
def box27686_30_gram1534_left : Option (Grid 12) := box27686_30_gram1534_leftRows.map Grid.ofRows
theorem box27686_30_gram1534_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1534_run0 0 0 1 10 (108467895340888) false = box27686_30_gram1534_left := by decide +kernel

def box27686_30_gram1534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1534_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
def box27686_30_gram1534_right : Option (Grid 12) := box27686_30_gram1534_rightRows.map Grid.ofRows
theorem box27686_30_gram1534_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1534_run0 0 0 1 10 (108467895340888) true = box27686_30_gram1534_right := by decide +kernel

def box27686_30_gram1553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1533_right.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
def box27686_30_gram1553_run0 : Option (Grid 12) := box27686_30_gram1553_run0Rows.map Grid.ofRows
theorem box27686_30_gram1553_run0_eq : (box27686_30_gram1533_right.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_30_gram1553_run0 := by decide +kernel

theorem box27686_30_gram1553_run : box27686_30_gram1533_right.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_30_gram1553_run0 :=
  box27686_30_gram1553_run0_eq

def box27686_30_gram1553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1553_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
def box27686_30_gram1553_left : Option (Grid 12) := box27686_30_gram1553_leftRows.map Grid.ofRows
theorem box27686_30_gram1553_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1553_run0 0 0 1 10 (108467895340888) false = box27686_30_gram1553_left := by decide +kernel

def box27686_30_gram1553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1553_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
def box27686_30_gram1553_right : Option (Grid 12) := box27686_30_gram1553_rightRows.map Grid.ofRows
theorem box27686_30_gram1553_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1553_run0 0 0 1 10 (108467895340888) true = box27686_30_gram1553_right := by decide +kernel

theorem box27686_30_gram1576_run : box27686_30_gram1190_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1190_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1190_right

def box27686_30_gram1576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1190_right 0 0 1 10 (74785813889194) false).map Grid.toRows)
def box27686_30_gram1576_left : Option (Grid 12) := box27686_30_gram1576_leftRows.map Grid.ofRows
theorem box27686_30_gram1576_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1190_right 0 0 1 10 (74785813889194) false = box27686_30_gram1576_left := by decide +kernel

def box27686_30_gram1576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1190_right 0 0 1 10 (74785813889194) true).map Grid.toRows)
def box27686_30_gram1576_right : Option (Grid 12) := box27686_30_gram1576_rightRows.map Grid.ofRows
theorem box27686_30_gram1576_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1190_right 0 0 1 10 (74785813889194) true = box27686_30_gram1576_right := by decide +kernel

theorem box27686_30_gram1577_run : box27686_30_gram1576_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1576_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1576_left

def box27686_30_gram1577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1576_left 0 0 1 7 (-73686828686628) false).map Grid.toRows)
def box27686_30_gram1577_left : Option (Grid 12) := box27686_30_gram1577_leftRows.map Grid.ofRows
theorem box27686_30_gram1577_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1576_left 0 0 1 7 (-73686828686628) false = box27686_30_gram1577_left := by decide +kernel

def box27686_30_gram1577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1576_left 0 0 1 7 (-73686828686628) true).map Grid.toRows)
def box27686_30_gram1577_right : Option (Grid 12) := box27686_30_gram1577_rightRows.map Grid.ofRows
theorem box27686_30_gram1577_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1576_left 0 0 1 7 (-73686828686628) true = box27686_30_gram1577_right := by decide +kernel

def box27686_30_gram1591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1577_right.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
def box27686_30_gram1591_run0 : Option (Grid 12) := box27686_30_gram1591_run0Rows.map Grid.ofRows
theorem box27686_30_gram1591_run0_eq : (box27686_30_gram1577_right.bind (run row27686Orientation.signs 1 0x4371)) = box27686_30_gram1591_run0 := by decide +kernel

theorem box27686_30_gram1591_run : box27686_30_gram1577_right.bind (run row27686Orientation.signs 1 0x4371) = box27686_30_gram1591_run0 :=
  box27686_30_gram1591_run0_eq

def box27686_30_gram1591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1591_run0 0 0 3 7 (92198149702507) false).map Grid.toRows)
def box27686_30_gram1591_left : Option (Grid 12) := box27686_30_gram1591_leftRows.map Grid.ofRows
theorem box27686_30_gram1591_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1591_run0 0 0 3 7 (92198149702507) false = box27686_30_gram1591_left := by decide +kernel

def box27686_30_gram1591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1591_run0 0 0 3 7 (92198149702507) true).map Grid.toRows)
def box27686_30_gram1591_right : Option (Grid 12) := box27686_30_gram1591_rightRows.map Grid.ofRows
theorem box27686_30_gram1591_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1591_run0 0 0 3 7 (92198149702507) true = box27686_30_gram1591_right := by decide +kernel

def box27686_30_gram1592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1591_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_30_gram1592_run0 : Option (Grid 12) := box27686_30_gram1592_run0Rows.map Grid.ofRows
theorem box27686_30_gram1592_run0_eq : (box27686_30_gram1591_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_30_gram1592_run0 := by decide +kernel

theorem box27686_30_gram1592_run : box27686_30_gram1591_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_30_gram1592_run0 :=
  box27686_30_gram1592_run0_eq

def box27686_30_gram1592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1592_run0 0 0 1 10 (52331092921398) false).map Grid.toRows)
def box27686_30_gram1592_left : Option (Grid 12) := box27686_30_gram1592_leftRows.map Grid.ofRows
theorem box27686_30_gram1592_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1592_run0 0 0 1 10 (52331092921398) false = box27686_30_gram1592_left := by decide +kernel

def box27686_30_gram1592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1592_run0 0 0 1 10 (52331092921398) true).map Grid.toRows)
def box27686_30_gram1592_right : Option (Grid 12) := box27686_30_gram1592_rightRows.map Grid.ofRows
theorem box27686_30_gram1592_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1592_run0 0 0 1 10 (52331092921398) true = box27686_30_gram1592_right := by decide +kernel

theorem box27686_30_gram1620_run : box27686_30_gram1592_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1592_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1592_right

def box27686_30_gram1620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1592_right 0 0 1 7 (-51781600320115) false).map Grid.toRows)
def box27686_30_gram1620_left : Option (Grid 12) := box27686_30_gram1620_leftRows.map Grid.ofRows
theorem box27686_30_gram1620_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1592_right 0 0 1 7 (-51781600320115) false = box27686_30_gram1620_left := by decide +kernel

def box27686_30_gram1620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1592_right 0 0 1 7 (-51781600320115) true).map Grid.toRows)
def box27686_30_gram1620_right : Option (Grid 12) := box27686_30_gram1620_rightRows.map Grid.ofRows
theorem box27686_30_gram1620_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1592_right 0 0 1 7 (-51781600320115) true = box27686_30_gram1620_right := by decide +kernel

theorem box27686_30_gram1622_run : box27686_30_gram1620_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1620_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1620_right

def box27686_30_gram1622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1620_right 0 0 3 7 (80466550703160) false).map Grid.toRows)
def box27686_30_gram1622_left : Option (Grid 12) := box27686_30_gram1622_leftRows.map Grid.ofRows
theorem box27686_30_gram1622_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1620_right 0 0 3 7 (80466550703160) false = box27686_30_gram1622_left := by decide +kernel

def box27686_30_gram1622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1620_right 0 0 3 7 (80466550703160) true).map Grid.toRows)
def box27686_30_gram1622_right : Option (Grid 12) := box27686_30_gram1622_rightRows.map Grid.ofRows
theorem box27686_30_gram1622_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1620_right 0 0 3 7 (80466550703160) true = box27686_30_gram1622_right := by decide +kernel

def box27686_30_gram1623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1622_left.bind (run row27686Orientation.signs 4 0x9230637232707031))).map Grid.toRows)
def box27686_30_gram1623_run0 : Option (Grid 12) := box27686_30_gram1623_run0Rows.map Grid.ofRows
theorem box27686_30_gram1623_run0_eq : (box27686_30_gram1622_left.bind (run row27686Orientation.signs 4 0x9230637232707031)) = box27686_30_gram1623_run0 := by decide +kernel

theorem box27686_30_gram1623_run : box27686_30_gram1622_left.bind (run row27686Orientation.signs 4 0x9230637232707031) = box27686_30_gram1623_run0 :=
  box27686_30_gram1623_run0_eq

def box27686_30_gram1623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1623_run0 0 0 1 10 (63558453405296) false).map Grid.toRows)
def box27686_30_gram1623_left : Option (Grid 12) := box27686_30_gram1623_leftRows.map Grid.ofRows
theorem box27686_30_gram1623_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1623_run0 0 0 1 10 (63558453405296) false = box27686_30_gram1623_left := by decide +kernel

def box27686_30_gram1623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1623_run0 0 0 1 10 (63558453405296) true).map Grid.toRows)
def box27686_30_gram1623_right : Option (Grid 12) := box27686_30_gram1623_rightRows.map Grid.ofRows
theorem box27686_30_gram1623_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1623_run0 0 0 1 10 (63558453405296) true = box27686_30_gram1623_right := by decide +kernel

def box27686_30_gram1642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1622_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_30_gram1642_run0 : Option (Grid 12) := box27686_30_gram1642_run0Rows.map Grid.ofRows
theorem box27686_30_gram1642_run0_eq : (box27686_30_gram1622_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_30_gram1642_run0 := by decide +kernel

theorem box27686_30_gram1642_run : box27686_30_gram1622_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_30_gram1642_run0 :=
  box27686_30_gram1642_run0_eq

def box27686_30_gram1642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1642_run0 0 0 1 10 (63558453405296) false).map Grid.toRows)
def box27686_30_gram1642_left : Option (Grid 12) := box27686_30_gram1642_leftRows.map Grid.ofRows
theorem box27686_30_gram1642_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1642_run0 0 0 1 10 (63558453405296) false = box27686_30_gram1642_left := by decide +kernel

def box27686_30_gram1642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1642_run0 0 0 1 10 (63558453405296) true).map Grid.toRows)
def box27686_30_gram1642_right : Option (Grid 12) := box27686_30_gram1642_rightRows.map Grid.ofRows
theorem box27686_30_gram1642_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1642_run0 0 0 1 10 (63558453405296) true = box27686_30_gram1642_right := by decide +kernel

def box27686_30_gram1671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1591_right.bind (run row27686Orientation.signs 1 0x8431))).map Grid.toRows)
def box27686_30_gram1671_run0 : Option (Grid 12) := box27686_30_gram1671_run0Rows.map Grid.ofRows
theorem box27686_30_gram1671_run0_eq : (box27686_30_gram1591_right.bind (run row27686Orientation.signs 1 0x8431)) = box27686_30_gram1671_run0 := by decide +kernel

theorem box27686_30_gram1671_run : box27686_30_gram1591_right.bind (run row27686Orientation.signs 1 0x8431) = box27686_30_gram1671_run0 :=
  box27686_30_gram1671_run0_eq

def box27686_30_gram1671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1671_run0 0 0 1 10 (52331092921398) false).map Grid.toRows)
def box27686_30_gram1671_left : Option (Grid 12) := box27686_30_gram1671_leftRows.map Grid.ofRows
theorem box27686_30_gram1671_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1671_run0 0 0 1 10 (52331092921398) false = box27686_30_gram1671_left := by decide +kernel

def box27686_30_gram1671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1671_run0 0 0 1 10 (52331092921398) true).map Grid.toRows)
def box27686_30_gram1671_right : Option (Grid 12) := box27686_30_gram1671_rightRows.map Grid.ofRows
theorem box27686_30_gram1671_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1671_run0 0 0 1 10 (52331092921398) true = box27686_30_gram1671_right := by decide +kernel

theorem box27686_30_gram1687_run : box27686_30_gram1671_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1671_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1671_right

def box27686_30_gram1687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1671_right 0 0 1 7 (-51781600320115) false).map Grid.toRows)
def box27686_30_gram1687_left : Option (Grid 12) := box27686_30_gram1687_leftRows.map Grid.ofRows
theorem box27686_30_gram1687_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1671_right 0 0 1 7 (-51781600320115) false = box27686_30_gram1687_left := by decide +kernel

def box27686_30_gram1687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1671_right 0 0 1 7 (-51781600320115) true).map Grid.toRows)
def box27686_30_gram1687_right : Option (Grid 12) := box27686_30_gram1687_rightRows.map Grid.ofRows
theorem box27686_30_gram1687_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1671_right 0 0 1 7 (-51781600320115) true = box27686_30_gram1687_right := by decide +kernel

theorem box27686_30_gram1689_run : box27686_30_gram1687_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1687_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1687_right

def box27686_30_gram1689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1687_right 0 0 3 7 (103929748701853) false).map Grid.toRows)
def box27686_30_gram1689_left : Option (Grid 12) := box27686_30_gram1689_leftRows.map Grid.ofRows
theorem box27686_30_gram1689_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1687_right 0 0 3 7 (103929748701853) false = box27686_30_gram1689_left := by decide +kernel

def box27686_30_gram1689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1687_right 0 0 3 7 (103929748701853) true).map Grid.toRows)
def box27686_30_gram1689_right : Option (Grid 12) := box27686_30_gram1689_rightRows.map Grid.ofRows
theorem box27686_30_gram1689_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1687_right 0 0 3 7 (103929748701853) true = box27686_30_gram1689_right := by decide +kernel

def box27686_30_gram1690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1689_left.bind (run row27686Orientation.signs 7 0x917397839830807387a192747031))).map Grid.toRows)
def box27686_30_gram1690_run0 : Option (Grid 12) := box27686_30_gram1690_run0Rows.map Grid.ofRows
theorem box27686_30_gram1690_run0_eq : (box27686_30_gram1689_left.bind (run row27686Orientation.signs 7 0x917397839830807387a192747031)) = box27686_30_gram1690_run0 := by decide +kernel

theorem box27686_30_gram1690_run : box27686_30_gram1689_left.bind (run row27686Orientation.signs 7 0x917397839830807387a192747031) = box27686_30_gram1690_run0 :=
  box27686_30_gram1690_run0_eq

def box27686_30_gram1690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1690_run0 0 0 1 10 (63558453405296) false).map Grid.toRows)
def box27686_30_gram1690_left : Option (Grid 12) := box27686_30_gram1690_leftRows.map Grid.ofRows
theorem box27686_30_gram1690_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1690_run0 0 0 1 10 (63558453405296) false = box27686_30_gram1690_left := by decide +kernel

def box27686_30_gram1690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1690_run0 0 0 1 10 (63558453405296) true).map Grid.toRows)
def box27686_30_gram1690_right : Option (Grid 12) := box27686_30_gram1690_rightRows.map Grid.ofRows
theorem box27686_30_gram1690_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1690_run0 0 0 1 10 (63558453405296) true = box27686_30_gram1690_right := by decide +kernel

theorem box27686_30_gram1734_run : box27686_30_gram1576_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1576_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1576_right

def box27686_30_gram1734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1576_right 0 0 1 7 (-73686828686628) false).map Grid.toRows)
def box27686_30_gram1734_left : Option (Grid 12) := box27686_30_gram1734_leftRows.map Grid.ofRows
theorem box27686_30_gram1734_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1576_right 0 0 1 7 (-73686828686628) false = box27686_30_gram1734_left := by decide +kernel

def box27686_30_gram1734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1576_right 0 0 1 7 (-73686828686628) true).map Grid.toRows)
def box27686_30_gram1734_right : Option (Grid 12) := box27686_30_gram1734_rightRows.map Grid.ofRows
theorem box27686_30_gram1734_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1576_right 0 0 1 7 (-73686828686628) true = box27686_30_gram1734_right := by decide +kernel

theorem box27686_30_gram1780_run : box27686_30_gram1734_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1734_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1734_right

def box27686_30_gram1780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1734_right 0 0 3 7 (92198149702507) false).map Grid.toRows)
def box27686_30_gram1780_left : Option (Grid 12) := box27686_30_gram1780_leftRows.map Grid.ofRows
theorem box27686_30_gram1780_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1734_right 0 0 3 7 (92198149702507) false = box27686_30_gram1780_left := by decide +kernel

def box27686_30_gram1780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1734_right 0 0 3 7 (92198149702507) true).map Grid.toRows)
def box27686_30_gram1780_right : Option (Grid 12) := box27686_30_gram1780_rightRows.map Grid.ofRows
theorem box27686_30_gram1780_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1734_right 0 0 3 7 (92198149702507) true = box27686_30_gram1780_right := by decide +kernel

theorem box27686_30_gram1781_run : box27686_30_gram1780_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1780_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1780_left

def box27686_30_gram1781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1780_left 0 0 1 10 (97240534856990) false).map Grid.toRows)
def box27686_30_gram1781_left : Option (Grid 12) := box27686_30_gram1781_leftRows.map Grid.ofRows
theorem box27686_30_gram1781_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1780_left 0 0 1 10 (97240534856990) false = box27686_30_gram1781_left := by decide +kernel

def box27686_30_gram1781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1780_left 0 0 1 10 (97240534856990) true).map Grid.toRows)
def box27686_30_gram1781_right : Option (Grid 12) := box27686_30_gram1781_rightRows.map Grid.ofRows
theorem box27686_30_gram1781_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1780_left 0 0 1 10 (97240534856990) true = box27686_30_gram1781_right := by decide +kernel

theorem box27686_30_gram1782_run : box27686_30_gram1781_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1781_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1781_left

def box27686_30_gram1782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1781_left 0 0 1 7 (-51781600320115) false).map Grid.toRows)
def box27686_30_gram1782_left : Option (Grid 12) := box27686_30_gram1782_leftRows.map Grid.ofRows
theorem box27686_30_gram1782_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1781_left 0 0 1 7 (-51781600320115) false = box27686_30_gram1782_left := by decide +kernel

def box27686_30_gram1782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1781_left 0 0 1 7 (-51781600320115) true).map Grid.toRows)
def box27686_30_gram1782_right : Option (Grid 12) := box27686_30_gram1782_rightRows.map Grid.ofRows
theorem box27686_30_gram1782_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1781_left 0 0 1 7 (-51781600320115) true = box27686_30_gram1782_right := by decide +kernel

theorem box27686_30_gram1786_run : box27686_30_gram1782_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1782_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1782_right

def box27686_30_gram1786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1782_right 0 0 3 7 (80466550703160) false).map Grid.toRows)
def box27686_30_gram1786_left : Option (Grid 12) := box27686_30_gram1786_leftRows.map Grid.ofRows
theorem box27686_30_gram1786_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1782_right 0 0 3 7 (80466550703160) false = box27686_30_gram1786_left := by decide +kernel

def box27686_30_gram1786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1782_right 0 0 3 7 (80466550703160) true).map Grid.toRows)
def box27686_30_gram1786_right : Option (Grid 12) := box27686_30_gram1786_rightRows.map Grid.ofRows
theorem box27686_30_gram1786_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1782_right 0 0 3 7 (80466550703160) true = box27686_30_gram1786_right := by decide +kernel

def box27686_30_gram1787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1786_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_30_gram1787_run0 : Option (Grid 12) := box27686_30_gram1787_run0Rows.map Grid.ofRows
theorem box27686_30_gram1787_run0_eq : (box27686_30_gram1786_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_30_gram1787_run0 := by decide +kernel

theorem box27686_30_gram1787_run : box27686_30_gram1786_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_30_gram1787_run0 :=
  box27686_30_gram1787_run0_eq

def box27686_30_gram1787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1787_run0 0 0 1 10 (86013174373092) false).map Grid.toRows)
def box27686_30_gram1787_left : Option (Grid 12) := box27686_30_gram1787_leftRows.map Grid.ofRows
theorem box27686_30_gram1787_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1787_run0 0 0 1 10 (86013174373092) false = box27686_30_gram1787_left := by decide +kernel

def box27686_30_gram1787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1787_run0 0 0 1 10 (86013174373092) true).map Grid.toRows)
def box27686_30_gram1787_right : Option (Grid 12) := box27686_30_gram1787_rightRows.map Grid.ofRows
theorem box27686_30_gram1787_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1787_run0 0 0 1 10 (86013174373092) true = box27686_30_gram1787_right := by decide +kernel

def box27686_30_gram1828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1786_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_30_gram1828_run0 : Option (Grid 12) := box27686_30_gram1828_run0Rows.map Grid.ofRows
theorem box27686_30_gram1828_run0_eq : (box27686_30_gram1786_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_30_gram1828_run0 := by decide +kernel

theorem box27686_30_gram1828_run : box27686_30_gram1786_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_30_gram1828_run0 :=
  box27686_30_gram1828_run0_eq

def box27686_30_gram1828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1828_run0 0 0 1 10 (86013174373092) false).map Grid.toRows)
def box27686_30_gram1828_left : Option (Grid 12) := box27686_30_gram1828_leftRows.map Grid.ofRows
theorem box27686_30_gram1828_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1828_run0 0 0 1 10 (86013174373092) false = box27686_30_gram1828_left := by decide +kernel

def box27686_30_gram1828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1828_run0 0 0 1 10 (86013174373092) true).map Grid.toRows)
def box27686_30_gram1828_right : Option (Grid 12) := box27686_30_gram1828_rightRows.map Grid.ofRows
theorem box27686_30_gram1828_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1828_run0 0 0 1 10 (86013174373092) true = box27686_30_gram1828_right := by decide +kernel

theorem box27686_30_gram1848_run : box27686_30_gram1828_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1828_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1828_right

def box27686_30_gram1848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1828_right 0 0 1 7 (-40828986136859) false).map Grid.toRows)
def box27686_30_gram1848_left : Option (Grid 12) := box27686_30_gram1848_leftRows.map Grid.ofRows
theorem box27686_30_gram1848_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1828_right 0 0 1 7 (-40828986136859) false = box27686_30_gram1848_left := by decide +kernel

def box27686_30_gram1848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1828_right 0 0 1 7 (-40828986136859) true).map Grid.toRows)
def box27686_30_gram1848_right : Option (Grid 12) := box27686_30_gram1848_rightRows.map Grid.ofRows
theorem box27686_30_gram1848_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1828_right 0 0 1 7 (-40828986136859) true = box27686_30_gram1848_right := by decide +kernel

theorem box27686_30_gram1867_run : box27686_30_gram1781_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1781_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1781_right

def box27686_30_gram1867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1781_right 0 0 1 7 (-51781600320115) false).map Grid.toRows)
def box27686_30_gram1867_left : Option (Grid 12) := box27686_30_gram1867_leftRows.map Grid.ofRows
theorem box27686_30_gram1867_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1781_right 0 0 1 7 (-51781600320115) false = box27686_30_gram1867_left := by decide +kernel

def box27686_30_gram1867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1781_right 0 0 1 7 (-51781600320115) true).map Grid.toRows)
def box27686_30_gram1867_right : Option (Grid 12) := box27686_30_gram1867_rightRows.map Grid.ofRows
theorem box27686_30_gram1867_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1781_right 0 0 1 7 (-51781600320115) true = box27686_30_gram1867_right := by decide +kernel

def box27686_30_gram1868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1867_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
def box27686_30_gram1868_run0 : Option (Grid 12) := box27686_30_gram1868_run0Rows.map Grid.ofRows
theorem box27686_30_gram1868_run0_eq : (box27686_30_gram1867_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_30_gram1868_run0 := by decide +kernel

theorem box27686_30_gram1868_run : box27686_30_gram1867_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_30_gram1868_run0 :=
  box27686_30_gram1868_run0_eq

def box27686_30_gram1868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1868_run0 0 0 3 7 (80466550703160) false).map Grid.toRows)
def box27686_30_gram1868_left : Option (Grid 12) := box27686_30_gram1868_leftRows.map Grid.ofRows
theorem box27686_30_gram1868_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1868_run0 0 0 3 7 (80466550703160) false = box27686_30_gram1868_left := by decide +kernel

def box27686_30_gram1868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1868_run0 0 0 3 7 (80466550703160) true).map Grid.toRows)
def box27686_30_gram1868_right : Option (Grid 12) := box27686_30_gram1868_rightRows.map Grid.ofRows
theorem box27686_30_gram1868_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1868_run0 0 0 3 7 (80466550703160) true = box27686_30_gram1868_right := by decide +kernel

theorem box27686_30_gram1905_run : box27686_30_gram1867_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1867_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1867_right

def box27686_30_gram1905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1867_right 0 0 3 7 (80466550703160) false).map Grid.toRows)
def box27686_30_gram1905_left : Option (Grid 12) := box27686_30_gram1905_leftRows.map Grid.ofRows
theorem box27686_30_gram1905_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1867_right 0 0 3 7 (80466550703160) false = box27686_30_gram1905_left := by decide +kernel

def box27686_30_gram1905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1867_right 0 0 3 7 (80466550703160) true).map Grid.toRows)
def box27686_30_gram1905_right : Option (Grid 12) := box27686_30_gram1905_rightRows.map Grid.ofRows
theorem box27686_30_gram1905_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1867_right 0 0 3 7 (80466550703160) true = box27686_30_gram1905_right := by decide +kernel

def box27686_30_gram1906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1905_left.bind (run row27686Orientation.signs 1 0x2130))).map Grid.toRows)
def box27686_30_gram1906_run0 : Option (Grid 12) := box27686_30_gram1906_run0Rows.map Grid.ofRows
theorem box27686_30_gram1906_run0_eq : (box27686_30_gram1905_left.bind (run row27686Orientation.signs 1 0x2130)) = box27686_30_gram1906_run0 := by decide +kernel

theorem box27686_30_gram1906_run : box27686_30_gram1905_left.bind (run row27686Orientation.signs 1 0x2130) = box27686_30_gram1906_run0 :=
  box27686_30_gram1906_run0_eq

def box27686_30_gram1906_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1906_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
def box27686_30_gram1906_left : Option (Grid 12) := box27686_30_gram1906_leftRows.map Grid.ofRows
theorem box27686_30_gram1906_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1906_run0 0 0 1 10 (108467895340888) false = box27686_30_gram1906_left := by decide +kernel

def box27686_30_gram1906_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1906_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
def box27686_30_gram1906_right : Option (Grid 12) := box27686_30_gram1906_rightRows.map Grid.ofRows
theorem box27686_30_gram1906_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1906_run0 0 0 1 10 (108467895340888) true = box27686_30_gram1906_right := by decide +kernel

theorem box27686_30_gram1935_run : box27686_30_gram1905_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1905_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1905_right

def box27686_30_gram1935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1905_right 0 0 1 10 (108467895340888) false).map Grid.toRows)
def box27686_30_gram1935_left : Option (Grid 12) := box27686_30_gram1935_leftRows.map Grid.ofRows
theorem box27686_30_gram1935_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1905_right 0 0 1 10 (108467895340888) false = box27686_30_gram1935_left := by decide +kernel

def box27686_30_gram1935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1905_right 0 0 1 10 (108467895340888) true).map Grid.toRows)
def box27686_30_gram1935_right : Option (Grid 12) := box27686_30_gram1935_rightRows.map Grid.ofRows
theorem box27686_30_gram1935_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1905_right 0 0 1 10 (108467895340888) true = box27686_30_gram1935_right := by decide +kernel

theorem box27686_30_gram1966_run : box27686_30_gram1780_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1780_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1780_right

def box27686_30_gram1966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1780_right 0 0 1 10 (97240534856990) false).map Grid.toRows)
def box27686_30_gram1966_left : Option (Grid 12) := box27686_30_gram1966_leftRows.map Grid.ofRows
theorem box27686_30_gram1966_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1780_right 0 0 1 10 (97240534856990) false = box27686_30_gram1966_left := by decide +kernel

def box27686_30_gram1966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1780_right 0 0 1 10 (97240534856990) true).map Grid.toRows)
def box27686_30_gram1966_right : Option (Grid 12) := box27686_30_gram1966_rightRows.map Grid.ofRows
theorem box27686_30_gram1966_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1780_right 0 0 1 10 (97240534856990) true = box27686_30_gram1966_right := by decide +kernel

theorem box27686_30_gram1967_run : box27686_30_gram1966_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1966_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1966_left

def box27686_30_gram1967_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1966_left 0 0 1 7 (-51781600320115) false).map Grid.toRows)
def box27686_30_gram1967_left : Option (Grid 12) := box27686_30_gram1967_leftRows.map Grid.ofRows
theorem box27686_30_gram1967_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1966_left 0 0 1 7 (-51781600320115) false = box27686_30_gram1967_left := by decide +kernel

def box27686_30_gram1967_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1966_left 0 0 1 7 (-51781600320115) true).map Grid.toRows)
def box27686_30_gram1967_right : Option (Grid 12) := box27686_30_gram1967_rightRows.map Grid.ofRows
theorem box27686_30_gram1967_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1966_left 0 0 1 7 (-51781600320115) true = box27686_30_gram1967_right := by decide +kernel

theorem box27686_30_gram1975_run : box27686_30_gram1967_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1967_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1967_right

def box27686_30_gram1975_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1967_right 0 0 3 7 (103929748701853) false).map Grid.toRows)
def box27686_30_gram1975_left : Option (Grid 12) := box27686_30_gram1975_leftRows.map Grid.ofRows
theorem box27686_30_gram1975_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1967_right 0 0 3 7 (103929748701853) false = box27686_30_gram1975_left := by decide +kernel

def box27686_30_gram1975_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1967_right 0 0 3 7 (103929748701853) true).map Grid.toRows)
def box27686_30_gram1975_right : Option (Grid 12) := box27686_30_gram1975_rightRows.map Grid.ofRows
theorem box27686_30_gram1975_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1967_right 0 0 3 7 (103929748701853) true = box27686_30_gram1975_right := by decide +kernel

def box27686_30_gram1976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1975_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_30_gram1976_run0 : Option (Grid 12) := box27686_30_gram1976_run0Rows.map Grid.ofRows
theorem box27686_30_gram1976_run0_eq : (box27686_30_gram1975_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_30_gram1976_run0 := by decide +kernel

theorem box27686_30_gram1976_run : box27686_30_gram1975_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_30_gram1976_run0 :=
  box27686_30_gram1976_run0_eq

def box27686_30_gram1976_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1976_run0 0 0 1 10 (86013174373092) false).map Grid.toRows)
def box27686_30_gram1976_left : Option (Grid 12) := box27686_30_gram1976_leftRows.map Grid.ofRows
theorem box27686_30_gram1976_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1976_run0 0 0 1 10 (86013174373092) false = box27686_30_gram1976_left := by decide +kernel

def box27686_30_gram1976_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1976_run0 0 0 1 10 (86013174373092) true).map Grid.toRows)
def box27686_30_gram1976_right : Option (Grid 12) := box27686_30_gram1976_rightRows.map Grid.ofRows
theorem box27686_30_gram1976_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1976_run0 0 0 1 10 (86013174373092) true = box27686_30_gram1976_right := by decide +kernel

theorem box27686_30_gram1977_run : box27686_30_gram1976_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1976_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1976_left

def box27686_30_gram1977_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1976_left 0 0 1 7 (-40828986136859) false).map Grid.toRows)
def box27686_30_gram1977_left : Option (Grid 12) := box27686_30_gram1977_leftRows.map Grid.ofRows
theorem box27686_30_gram1977_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1976_left 0 0 1 7 (-40828986136859) false = box27686_30_gram1977_left := by decide +kernel

def box27686_30_gram1977_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1976_left 0 0 1 7 (-40828986136859) true).map Grid.toRows)
def box27686_30_gram1977_right : Option (Grid 12) := box27686_30_gram1977_rightRows.map Grid.ofRows
theorem box27686_30_gram1977_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1976_left 0 0 1 7 (-40828986136859) true = box27686_30_gram1977_right := by decide +kernel

theorem box27686_30_gram1994_run : box27686_30_gram1976_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1976_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1976_right

def box27686_30_gram1994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1976_right 0 0 1 7 (-40828986136859) false).map Grid.toRows)
def box27686_30_gram1994_left : Option (Grid 12) := box27686_30_gram1994_leftRows.map Grid.ofRows
theorem box27686_30_gram1994_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1976_right 0 0 1 7 (-40828986136859) false = box27686_30_gram1994_left := by decide +kernel

def box27686_30_gram1994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1976_right 0 0 1 7 (-40828986136859) true).map Grid.toRows)
def box27686_30_gram1994_right : Option (Grid 12) := box27686_30_gram1994_rightRows.map Grid.ofRows
theorem box27686_30_gram1994_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1976_right 0 0 1 7 (-40828986136859) true = box27686_30_gram1994_right := by decide +kernel

def box27686_30_gram2019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1975_right.bind (run row27686Orientation.signs 3 0x403143717031))).map Grid.toRows)
def box27686_30_gram2019_run0 : Option (Grid 12) := box27686_30_gram2019_run0Rows.map Grid.ofRows
theorem box27686_30_gram2019_run0_eq : (box27686_30_gram1975_right.bind (run row27686Orientation.signs 3 0x403143717031)) = box27686_30_gram2019_run0 := by decide +kernel

theorem box27686_30_gram2019_run : box27686_30_gram1975_right.bind (run row27686Orientation.signs 3 0x403143717031) = box27686_30_gram2019_run0 :=
  box27686_30_gram2019_run0_eq

def box27686_30_gram2019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2019_run0 0 0 1 10 (86013174373092) false).map Grid.toRows)
def box27686_30_gram2019_left : Option (Grid 12) := box27686_30_gram2019_leftRows.map Grid.ofRows
theorem box27686_30_gram2019_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2019_run0 0 0 1 10 (86013174373092) false = box27686_30_gram2019_left := by decide +kernel

def box27686_30_gram2019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2019_run0 0 0 1 10 (86013174373092) true).map Grid.toRows)
def box27686_30_gram2019_right : Option (Grid 12) := box27686_30_gram2019_rightRows.map Grid.ofRows
theorem box27686_30_gram2019_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2019_run0 0 0 1 10 (86013174373092) true = box27686_30_gram2019_right := by decide +kernel

def box27686_30_gram2031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2019_right.bind (run row27686Orientation.signs 3 0x9273a273a371))).map Grid.toRows)
def box27686_30_gram2031_run0 : Option (Grid 12) := box27686_30_gram2031_run0Rows.map Grid.ofRows
theorem box27686_30_gram2031_run0_eq : (box27686_30_gram2019_right.bind (run row27686Orientation.signs 3 0x9273a273a371)) = box27686_30_gram2031_run0 := by decide +kernel

theorem box27686_30_gram2031_run : box27686_30_gram2019_right.bind (run row27686Orientation.signs 3 0x9273a273a371) = box27686_30_gram2031_run0 :=
  box27686_30_gram2031_run0_eq

def box27686_30_gram2031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2031_run0 0 0 1 7 (-40828986136859) false).map Grid.toRows)
def box27686_30_gram2031_left : Option (Grid 12) := box27686_30_gram2031_leftRows.map Grid.ofRows
theorem box27686_30_gram2031_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2031_run0 0 0 1 7 (-40828986136859) false = box27686_30_gram2031_left := by decide +kernel

def box27686_30_gram2031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2031_run0 0 0 1 7 (-40828986136859) true).map Grid.toRows)
def box27686_30_gram2031_right : Option (Grid 12) := box27686_30_gram2031_rightRows.map Grid.ofRows
theorem box27686_30_gram2031_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2031_run0 0 0 1 7 (-40828986136859) true = box27686_30_gram2031_right := by decide +kernel

theorem box27686_30_gram2056_run : box27686_30_gram1966_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1966_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1966_right

def box27686_30_gram2056_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1966_right 0 0 1 7 (-51781600320115) false).map Grid.toRows)
def box27686_30_gram2056_left : Option (Grid 12) := box27686_30_gram2056_leftRows.map Grid.ofRows
theorem box27686_30_gram2056_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1966_right 0 0 1 7 (-51781600320115) false = box27686_30_gram2056_left := by decide +kernel

def box27686_30_gram2056_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1966_right 0 0 1 7 (-51781600320115) true).map Grid.toRows)
def box27686_30_gram2056_right : Option (Grid 12) := box27686_30_gram2056_rightRows.map Grid.ofRows
theorem box27686_30_gram2056_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1966_right 0 0 1 7 (-51781600320115) true = box27686_30_gram2056_right := by decide +kernel

def box27686_30_gram2057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2056_left.bind (run row27686Orientation.signs 6 0xa273507375a1a37132717031))).map Grid.toRows)
def box27686_30_gram2057_run0 : Option (Grid 12) := box27686_30_gram2057_run0Rows.map Grid.ofRows
theorem box27686_30_gram2057_run0_eq : (box27686_30_gram2056_left.bind (run row27686Orientation.signs 6 0xa273507375a1a37132717031)) = box27686_30_gram2057_run0 := by decide +kernel

theorem box27686_30_gram2057_run : box27686_30_gram2056_left.bind (run row27686Orientation.signs 6 0xa273507375a1a37132717031) = box27686_30_gram2057_run0 :=
  box27686_30_gram2057_run0_eq

def box27686_30_gram2057_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2057_run0 0 0 3 7 (103929748701853) false).map Grid.toRows)
def box27686_30_gram2057_left : Option (Grid 12) := box27686_30_gram2057_leftRows.map Grid.ofRows
theorem box27686_30_gram2057_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2057_run0 0 0 3 7 (103929748701853) false = box27686_30_gram2057_left := by decide +kernel

def box27686_30_gram2057_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2057_run0 0 0 3 7 (103929748701853) true).map Grid.toRows)
def box27686_30_gram2057_right : Option (Grid 12) := box27686_30_gram2057_rightRows.map Grid.ofRows
theorem box27686_30_gram2057_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2057_run0 0 0 3 7 (103929748701853) true = box27686_30_gram2057_right := by decide +kernel

theorem box27686_30_gram2092_run : box27686_30_gram2056_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2056_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2056_right

def box27686_30_gram2092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2056_right 0 0 3 7 (103929748701853) false).map Grid.toRows)
def box27686_30_gram2092_left : Option (Grid 12) := box27686_30_gram2092_leftRows.map Grid.ofRows
theorem box27686_30_gram2092_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2056_right 0 0 3 7 (103929748701853) false = box27686_30_gram2092_left := by decide +kernel

def box27686_30_gram2092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2056_right 0 0 3 7 (103929748701853) true).map Grid.toRows)
def box27686_30_gram2092_right : Option (Grid 12) := box27686_30_gram2092_rightRows.map Grid.ofRows
theorem box27686_30_gram2092_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2056_right 0 0 3 7 (103929748701853) true = box27686_30_gram2092_right := by decide +kernel

theorem box27686_30_gram2093_run : box27686_30_gram2092_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2092_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2092_left

def box27686_30_gram2093_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2092_left 0 0 1 10 (108467895340888) false).map Grid.toRows)
def box27686_30_gram2093_left : Option (Grid 12) := box27686_30_gram2093_leftRows.map Grid.ofRows
theorem box27686_30_gram2093_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2092_left 0 0 1 10 (108467895340888) false = box27686_30_gram2093_left := by decide +kernel

def box27686_30_gram2093_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2092_left 0 0 1 10 (108467895340888) true).map Grid.toRows)
def box27686_30_gram2093_right : Option (Grid 12) := box27686_30_gram2093_rightRows.map Grid.ofRows
theorem box27686_30_gram2093_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2092_left 0 0 1 10 (108467895340888) true = box27686_30_gram2093_right := by decide +kernel

def box27686_30_gram2138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2092_right.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
def box27686_30_gram2138_run0 : Option (Grid 12) := box27686_30_gram2138_run0Rows.map Grid.ofRows
theorem box27686_30_gram2138_run0_eq : (box27686_30_gram2092_right.bind (run row27686Orientation.signs 1 0x4371)) = box27686_30_gram2138_run0 := by decide +kernel

theorem box27686_30_gram2138_run : box27686_30_gram2092_right.bind (run row27686Orientation.signs 1 0x4371) = box27686_30_gram2138_run0 :=
  box27686_30_gram2138_run0_eq

def box27686_30_gram2138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2138_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
def box27686_30_gram2138_left : Option (Grid 12) := box27686_30_gram2138_leftRows.map Grid.ofRows
theorem box27686_30_gram2138_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2138_run0 0 0 1 10 (108467895340888) false = box27686_30_gram2138_left := by decide +kernel

def box27686_30_gram2138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2138_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
def box27686_30_gram2138_right : Option (Grid 12) := box27686_30_gram2138_rightRows.map Grid.ofRows
theorem box27686_30_gram2138_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2138_run0 0 0 1 10 (108467895340888) true = box27686_30_gram2138_right := by decide +kernel

theorem box27686_30_gram2169_run : box27686_30_gram1153_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1153_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1153_right

def box27686_30_gram2169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1153_right 0 0 1 7 (-117497285419654) false).map Grid.toRows)
def box27686_30_gram2169_left : Option (Grid 12) := box27686_30_gram2169_leftRows.map Grid.ofRows
theorem box27686_30_gram2169_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1153_right 0 0 1 7 (-117497285419654) false = box27686_30_gram2169_left := by decide +kernel

def box27686_30_gram2169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1153_right 0 0 1 7 (-117497285419654) true).map Grid.toRows)
def box27686_30_gram2169_right : Option (Grid 12) := box27686_30_gram2169_rightRows.map Grid.ofRows
theorem box27686_30_gram2169_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1153_right 0 0 1 7 (-117497285419654) true = box27686_30_gram2169_right := by decide +kernel

theorem box27686_30_gram2195_run : box27686_30_gram2169_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2169_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2169_right

def box27686_30_gram2195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2169_right 0 0 3 7 (68734951703814) false).map Grid.toRows)
def box27686_30_gram2195_left : Option (Grid 12) := box27686_30_gram2195_leftRows.map Grid.ofRows
theorem box27686_30_gram2195_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2169_right 0 0 3 7 (68734951703814) false = box27686_30_gram2195_left := by decide +kernel

def box27686_30_gram2195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2169_right 0 0 3 7 (68734951703814) true).map Grid.toRows)
def box27686_30_gram2195_right : Option (Grid 12) := box27686_30_gram2195_rightRows.map Grid.ofRows
theorem box27686_30_gram2195_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2169_right 0 0 3 7 (68734951703814) true = box27686_30_gram2195_right := by decide +kernel

theorem box27686_30_gram2196_run : box27686_30_gram2195_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2195_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2195_left

def box27686_30_gram2196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2195_left 0 0 1 10 (164604697760379) false).map Grid.toRows)
def box27686_30_gram2196_left : Option (Grid 12) := box27686_30_gram2196_leftRows.map Grid.ofRows
theorem box27686_30_gram2196_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2195_left 0 0 1 10 (164604697760379) false = box27686_30_gram2196_left := by decide +kernel

def box27686_30_gram2196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2195_left 0 0 1 10 (164604697760379) true).map Grid.toRows)
def box27686_30_gram2196_right : Option (Grid 12) := box27686_30_gram2196_rightRows.map Grid.ofRows
theorem box27686_30_gram2196_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2195_left 0 0 1 10 (164604697760379) true = box27686_30_gram2196_right := by decide +kernel

theorem box27686_30_gram2197_run : box27686_30_gram2196_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2196_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2196_left

def box27686_30_gram2197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2196_left 0 0 1 7 (-73686828686628) false).map Grid.toRows)
def box27686_30_gram2197_left : Option (Grid 12) := box27686_30_gram2197_leftRows.map Grid.ofRows
theorem box27686_30_gram2197_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2196_left 0 0 1 7 (-73686828686628) false = box27686_30_gram2197_left := by decide +kernel

def box27686_30_gram2197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2196_left 0 0 1 7 (-73686828686628) true).map Grid.toRows)
def box27686_30_gram2197_right : Option (Grid 12) := box27686_30_gram2197_rightRows.map Grid.ofRows
theorem box27686_30_gram2197_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2196_left 0 0 1 7 (-73686828686628) true = box27686_30_gram2197_right := by decide +kernel

theorem box27686_30_gram2198_run : box27686_30_gram2197_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2197_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2197_left

def box27686_30_gram2198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2197_left 0 0 3 7 (45271753705121) false).map Grid.toRows)
def box27686_30_gram2198_left : Option (Grid 12) := box27686_30_gram2198_leftRows.map Grid.ofRows
theorem box27686_30_gram2198_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2197_left 0 0 3 7 (45271753705121) false = box27686_30_gram2198_left := by decide +kernel

def box27686_30_gram2198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2197_left 0 0 3 7 (45271753705121) true).map Grid.toRows)
def box27686_30_gram2198_right : Option (Grid 12) := box27686_30_gram2198_rightRows.map Grid.ofRows
theorem box27686_30_gram2198_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2197_left 0 0 3 7 (45271753705121) true = box27686_30_gram2198_right := by decide +kernel

theorem box27686_30_gram2199_run : box27686_30_gram2198_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2198_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2198_left

def box27686_30_gram2199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2198_left 0 0 1 10 (142149976792583) false).map Grid.toRows)
def box27686_30_gram2199_left : Option (Grid 12) := box27686_30_gram2199_leftRows.map Grid.ofRows
theorem box27686_30_gram2199_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2198_left 0 0 1 10 (142149976792583) false = box27686_30_gram2199_left := by decide +kernel

def box27686_30_gram2199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2198_left 0 0 1 10 (142149976792583) true).map Grid.toRows)
def box27686_30_gram2199_right : Option (Grid 12) := box27686_30_gram2199_rightRows.map Grid.ofRows
theorem box27686_30_gram2199_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2198_left 0 0 1 10 (142149976792583) true = box27686_30_gram2199_right := by decide +kernel

def box27686_30_gram2200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2199_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471))).map Grid.toRows)
def box27686_30_gram2200_run0 : Option (Grid 12) := box27686_30_gram2200_run0Rows.map Grid.ofRows
theorem box27686_30_gram2200_run0_eq : (box27686_30_gram2199_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471)) = box27686_30_gram2200_run0 := by decide +kernel

theorem box27686_30_gram2200_run : box27686_30_gram2199_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471) = box27686_30_gram2200_run0 :=
  box27686_30_gram2200_run0_eq

def box27686_30_gram2200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2200_run0 0 0 1 7 (-95592057053141) false).map Grid.toRows)
def box27686_30_gram2200_left : Option (Grid 12) := box27686_30_gram2200_leftRows.map Grid.ofRows
theorem box27686_30_gram2200_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2200_run0 0 0 1 7 (-95592057053141) false = box27686_30_gram2200_left := by decide +kernel

def box27686_30_gram2200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2200_run0 0 0 1 7 (-95592057053141) true).map Grid.toRows)
def box27686_30_gram2200_right : Option (Grid 12) := box27686_30_gram2200_rightRows.map Grid.ofRows
theorem box27686_30_gram2200_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2200_run0 0 0 1 7 (-95592057053141) true = box27686_30_gram2200_right := by decide +kernel

def box27686_30_gram2216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2200_right.bind (run row27686Orientation.signs 2 0x95417031))).map Grid.toRows)
def box27686_30_gram2216_run0 : Option (Grid 12) := box27686_30_gram2216_run0Rows.map Grid.ofRows
theorem box27686_30_gram2216_run0_eq : (box27686_30_gram2200_right.bind (run row27686Orientation.signs 2 0x95417031)) = box27686_30_gram2216_run0 := by decide +kernel

theorem box27686_30_gram2216_run : box27686_30_gram2200_right.bind (run row27686Orientation.signs 2 0x95417031) = box27686_30_gram2216_run0 :=
  box27686_30_gram2216_run0_eq

def box27686_30_gram2216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2216_run0 0 0 3 7 (33540154705774) false).map Grid.toRows)
def box27686_30_gram2216_left : Option (Grid 12) := box27686_30_gram2216_leftRows.map Grid.ofRows
theorem box27686_30_gram2216_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2216_run0 0 0 3 7 (33540154705774) false = box27686_30_gram2216_left := by decide +kernel

def box27686_30_gram2216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2216_run0 0 0 3 7 (33540154705774) true).map Grid.toRows)
def box27686_30_gram2216_right : Option (Grid 12) := box27686_30_gram2216_rightRows.map Grid.ofRows
theorem box27686_30_gram2216_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2216_run0 0 0 3 7 (33540154705774) true = box27686_30_gram2216_right := by decide +kernel

def box27686_30_gram2217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2216_left.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
def box27686_30_gram2217_run0 : Option (Grid 12) := box27686_30_gram2217_run0Rows.map Grid.ofRows
theorem box27686_30_gram2217_run0_eq : (box27686_30_gram2216_left.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_30_gram2217_run0 := by decide +kernel

theorem box27686_30_gram2217_run : box27686_30_gram2216_left.bind (run row27686Orientation.signs 2 0x92303270) = box27686_30_gram2217_run0 :=
  box27686_30_gram2217_run0_eq

def box27686_30_gram2217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2217_run0 0 0 1 10 (130922616308685) false).map Grid.toRows)
def box27686_30_gram2217_left : Option (Grid 12) := box27686_30_gram2217_leftRows.map Grid.ofRows
theorem box27686_30_gram2217_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2217_run0 0 0 1 10 (130922616308685) false = box27686_30_gram2217_left := by decide +kernel

def box27686_30_gram2217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2217_run0 0 0 1 10 (130922616308685) true).map Grid.toRows)
def box27686_30_gram2217_right : Option (Grid 12) := box27686_30_gram2217_rightRows.map Grid.ofRows
theorem box27686_30_gram2217_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2217_run0 0 0 1 10 (130922616308685) true = box27686_30_gram2217_right := by decide +kernel

def box27686_30_gram2253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2199_right.bind (run row27686Orientation.signs 4 0x43a7a471a351a931))).map Grid.toRows)
def box27686_30_gram2253_run0 : Option (Grid 12) := box27686_30_gram2253_run0Rows.map Grid.ofRows
theorem box27686_30_gram2253_run0_eq : (box27686_30_gram2199_right.bind (run row27686Orientation.signs 4 0x43a7a471a351a931)) = box27686_30_gram2253_run0 := by decide +kernel

theorem box27686_30_gram2253_run : box27686_30_gram2199_right.bind (run row27686Orientation.signs 4 0x43a7a471a351a931) = box27686_30_gram2253_run0 :=
  box27686_30_gram2253_run0_eq

def box27686_30_gram2253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2253_run0 0 0 1 7 (-95592057053141) false).map Grid.toRows)
def box27686_30_gram2253_left : Option (Grid 12) := box27686_30_gram2253_leftRows.map Grid.ofRows
theorem box27686_30_gram2253_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2253_run0 0 0 1 7 (-95592057053141) false = box27686_30_gram2253_left := by decide +kernel

def box27686_30_gram2253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2253_run0 0 0 1 7 (-95592057053141) true).map Grid.toRows)
def box27686_30_gram2253_right : Option (Grid 12) := box27686_30_gram2253_rightRows.map Grid.ofRows
theorem box27686_30_gram2253_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2253_run0 0 0 1 7 (-95592057053141) true = box27686_30_gram2253_right := by decide +kernel

def box27686_30_gram2254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2253_left.bind (run row27686Orientation.signs 12 0x98a397a395415041a940a073a341403154a1a47143717031))).map Grid.toRows)
def box27686_30_gram2254_run0 : Option (Grid 12) := box27686_30_gram2254_run0Rows.map Grid.ofRows
theorem box27686_30_gram2254_run0_eq : (box27686_30_gram2253_left.bind (run row27686Orientation.signs 12 0x98a397a395415041a940a073a341403154a1a47143717031)) = box27686_30_gram2254_run0 := by decide +kernel

theorem box27686_30_gram2254_run : box27686_30_gram2253_left.bind (run row27686Orientation.signs 12 0x98a397a395415041a940a073a341403154a1a47143717031) = box27686_30_gram2254_run0 :=
  box27686_30_gram2254_run0_eq

def box27686_30_gram2254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2254_run0 0 0 3 7 (33540154705774) false).map Grid.toRows)
def box27686_30_gram2254_left : Option (Grid 12) := box27686_30_gram2254_leftRows.map Grid.ofRows
theorem box27686_30_gram2254_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2254_run0 0 0 3 7 (33540154705774) false = box27686_30_gram2254_left := by decide +kernel

def box27686_30_gram2254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2254_run0 0 0 3 7 (33540154705774) true).map Grid.toRows)
def box27686_30_gram2254_right : Option (Grid 12) := box27686_30_gram2254_rightRows.map Grid.ofRows
theorem box27686_30_gram2254_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2254_run0 0 0 3 7 (33540154705774) true = box27686_30_gram2254_right := by decide +kernel

def box27686_30_gram2289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2253_right.bind (run row27686Orientation.signs 5 0x92309541327054717031))).map Grid.toRows)
def box27686_30_gram2289_run0 : Option (Grid 12) := box27686_30_gram2289_run0Rows.map Grid.ofRows
theorem box27686_30_gram2289_run0_eq : (box27686_30_gram2253_right.bind (run row27686Orientation.signs 5 0x92309541327054717031)) = box27686_30_gram2289_run0 := by decide +kernel

theorem box27686_30_gram2289_run : box27686_30_gram2253_right.bind (run row27686Orientation.signs 5 0x92309541327054717031) = box27686_30_gram2289_run0 :=
  box27686_30_gram2289_run0_eq

def box27686_30_gram2289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2289_run0 0 0 3 7 (33540154705774) false).map Grid.toRows)
def box27686_30_gram2289_left : Option (Grid 12) := box27686_30_gram2289_leftRows.map Grid.ofRows
theorem box27686_30_gram2289_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2289_run0 0 0 3 7 (33540154705774) false = box27686_30_gram2289_left := by decide +kernel

def box27686_30_gram2289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2289_run0 0 0 3 7 (33540154705774) true).map Grid.toRows)
def box27686_30_gram2289_right : Option (Grid 12) := box27686_30_gram2289_rightRows.map Grid.ofRows
theorem box27686_30_gram2289_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2289_run0 0 0 3 7 (33540154705774) true = box27686_30_gram2289_right := by decide +kernel

def box27686_30_gram2290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2289_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_30_gram2290_run0 : Option (Grid 12) := box27686_30_gram2290_run0Rows.map Grid.ofRows
theorem box27686_30_gram2290_run0_eq : (box27686_30_gram2289_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_30_gram2290_run0 := by decide +kernel

theorem box27686_30_gram2290_run : box27686_30_gram2289_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_30_gram2290_run0 :=
  box27686_30_gram2290_run0_eq

def box27686_30_gram2290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2290_run0 0 0 1 10 (153377337276481) false).map Grid.toRows)
def box27686_30_gram2290_left : Option (Grid 12) := box27686_30_gram2290_leftRows.map Grid.ofRows
theorem box27686_30_gram2290_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2290_run0 0 0 1 10 (153377337276481) false = box27686_30_gram2290_left := by decide +kernel

def box27686_30_gram2290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2290_run0 0 0 1 10 (153377337276481) true).map Grid.toRows)
def box27686_30_gram2290_right : Option (Grid 12) := box27686_30_gram2290_rightRows.map Grid.ofRows
theorem box27686_30_gram2290_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2290_run0 0 0 1 10 (153377337276481) true = box27686_30_gram2290_right := by decide +kernel

theorem box27686_30_gram2326_run : box27686_30_gram2198_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2198_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2198_right

def box27686_30_gram2326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2198_right 0 0 1 10 (142149976792583) false).map Grid.toRows)
def box27686_30_gram2326_left : Option (Grid 12) := box27686_30_gram2326_leftRows.map Grid.ofRows
theorem box27686_30_gram2326_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2198_right 0 0 1 10 (142149976792583) false = box27686_30_gram2326_left := by decide +kernel

def box27686_30_gram2326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2198_right 0 0 1 10 (142149976792583) true).map Grid.toRows)
def box27686_30_gram2326_right : Option (Grid 12) := box27686_30_gram2326_rightRows.map Grid.ofRows
theorem box27686_30_gram2326_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2198_right 0 0 1 10 (142149976792583) true = box27686_30_gram2326_right := by decide +kernel

def box27686_30_gram2327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2326_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
def box27686_30_gram2327_run0 : Option (Grid 12) := box27686_30_gram2327_run0Rows.map Grid.ofRows
theorem box27686_30_gram2327_run0_eq : (box27686_30_gram2326_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_30_gram2327_run0 := by decide +kernel

theorem box27686_30_gram2327_run : box27686_30_gram2326_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_30_gram2327_run0 :=
  box27686_30_gram2327_run0_eq

def box27686_30_gram2327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2327_run0 0 0 1 7 (-95592057053141) false).map Grid.toRows)
def box27686_30_gram2327_left : Option (Grid 12) := box27686_30_gram2327_leftRows.map Grid.ofRows
theorem box27686_30_gram2327_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2327_run0 0 0 1 7 (-95592057053141) false = box27686_30_gram2327_left := by decide +kernel

def box27686_30_gram2327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2327_run0 0 0 1 7 (-95592057053141) true).map Grid.toRows)
def box27686_30_gram2327_right : Option (Grid 12) := box27686_30_gram2327_rightRows.map Grid.ofRows
theorem box27686_30_gram2327_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2327_run0 0 0 1 7 (-95592057053141) true = box27686_30_gram2327_right := by decide +kernel

def box27686_30_gram2345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2327_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_30_gram2345_run0 : Option (Grid 12) := box27686_30_gram2345_run0Rows.map Grid.ofRows
theorem box27686_30_gram2345_run0_eq : (box27686_30_gram2327_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_30_gram2345_run0 := by decide +kernel

theorem box27686_30_gram2345_run : box27686_30_gram2327_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_30_gram2345_run0 :=
  box27686_30_gram2345_run0_eq

def box27686_30_gram2345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2345_run0 0 0 3 7 (57003352704467) false).map Grid.toRows)
def box27686_30_gram2345_left : Option (Grid 12) := box27686_30_gram2345_leftRows.map Grid.ofRows
theorem box27686_30_gram2345_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2345_run0 0 0 3 7 (57003352704467) false = box27686_30_gram2345_left := by decide +kernel

def box27686_30_gram2345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2345_run0 0 0 3 7 (57003352704467) true).map Grid.toRows)
def box27686_30_gram2345_right : Option (Grid 12) := box27686_30_gram2345_rightRows.map Grid.ofRows
theorem box27686_30_gram2345_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2345_run0 0 0 3 7 (57003352704467) true = box27686_30_gram2345_right := by decide +kernel

theorem box27686_30_gram2384_run : box27686_30_gram2326_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2326_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2326_right

def box27686_30_gram2384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2326_right 0 0 1 7 (-95592057053141) false).map Grid.toRows)
def box27686_30_gram2384_left : Option (Grid 12) := box27686_30_gram2384_leftRows.map Grid.ofRows
theorem box27686_30_gram2384_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2326_right 0 0 1 7 (-95592057053141) false = box27686_30_gram2384_left := by decide +kernel

def box27686_30_gram2384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2326_right 0 0 1 7 (-95592057053141) true).map Grid.toRows)
def box27686_30_gram2384_right : Option (Grid 12) := box27686_30_gram2384_rightRows.map Grid.ofRows
theorem box27686_30_gram2384_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2326_right 0 0 1 7 (-95592057053141) true = box27686_30_gram2384_right := by decide +kernel

def box27686_30_gram2396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2384_right.bind (run row27686Orientation.signs 2 0x954154a1))).map Grid.toRows)
def box27686_30_gram2396_run0 : Option (Grid 12) := box27686_30_gram2396_run0Rows.map Grid.ofRows
theorem box27686_30_gram2396_run0_eq : (box27686_30_gram2384_right.bind (run row27686Orientation.signs 2 0x954154a1)) = box27686_30_gram2396_run0 := by decide +kernel

theorem box27686_30_gram2396_run : box27686_30_gram2384_right.bind (run row27686Orientation.signs 2 0x954154a1) = box27686_30_gram2396_run0 :=
  box27686_30_gram2396_run0_eq

def box27686_30_gram2396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2396_run0 0 0 3 7 (57003352704467) false).map Grid.toRows)
def box27686_30_gram2396_left : Option (Grid 12) := box27686_30_gram2396_leftRows.map Grid.ofRows
theorem box27686_30_gram2396_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2396_run0 0 0 3 7 (57003352704467) false = box27686_30_gram2396_left := by decide +kernel

def box27686_30_gram2396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2396_run0 0 0 3 7 (57003352704467) true).map Grid.toRows)
def box27686_30_gram2396_right : Option (Grid 12) := box27686_30_gram2396_rightRows.map Grid.ofRows
theorem box27686_30_gram2396_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2396_run0 0 0 3 7 (57003352704467) true = box27686_30_gram2396_right := by decide +kernel

def box27686_30_gram2418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2396_right.bind (run row27686Orientation.signs 2 0x92409731))).map Grid.toRows)
def box27686_30_gram2418_run0 : Option (Grid 12) := box27686_30_gram2418_run0Rows.map Grid.ofRows
theorem box27686_30_gram2418_run0_eq : (box27686_30_gram2396_right.bind (run row27686Orientation.signs 2 0x92409731)) = box27686_30_gram2418_run0 := by decide +kernel

theorem box27686_30_gram2418_run : box27686_30_gram2396_right.bind (run row27686Orientation.signs 2 0x92409731) = box27686_30_gram2418_run0 :=
  box27686_30_gram2418_run0_eq

def box27686_30_gram2418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2418_run0 0 0 1 10 (153377337276481) false).map Grid.toRows)
def box27686_30_gram2418_left : Option (Grid 12) := box27686_30_gram2418_leftRows.map Grid.ofRows
theorem box27686_30_gram2418_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2418_run0 0 0 1 10 (153377337276481) false = box27686_30_gram2418_left := by decide +kernel

def box27686_30_gram2418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2418_run0 0 0 1 10 (153377337276481) true).map Grid.toRows)
def box27686_30_gram2418_right : Option (Grid 12) := box27686_30_gram2418_rightRows.map Grid.ofRows
theorem box27686_30_gram2418_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2418_run0 0 0 1 10 (153377337276481) true = box27686_30_gram2418_right := by decide +kernel

theorem box27686_30_gram2439_run : box27686_30_gram2197_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2197_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2197_right

def box27686_30_gram2439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2197_right 0 0 3 7 (45271753705121) false).map Grid.toRows)
def box27686_30_gram2439_left : Option (Grid 12) := box27686_30_gram2439_leftRows.map Grid.ofRows
theorem box27686_30_gram2439_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2197_right 0 0 3 7 (45271753705121) false = box27686_30_gram2439_left := by decide +kernel

def box27686_30_gram2439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2197_right 0 0 3 7 (45271753705121) true).map Grid.toRows)
def box27686_30_gram2439_right : Option (Grid 12) := box27686_30_gram2439_rightRows.map Grid.ofRows
theorem box27686_30_gram2439_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2197_right 0 0 3 7 (45271753705121) true = box27686_30_gram2439_right := by decide +kernel

def box27686_30_gram2440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2439_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_30_gram2440_run0 : Option (Grid 12) := box27686_30_gram2440_run0Rows.map Grid.ofRows
theorem box27686_30_gram2440_run0_eq : (box27686_30_gram2439_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_30_gram2440_run0 := by decide +kernel

theorem box27686_30_gram2440_run : box27686_30_gram2439_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_30_gram2440_run0 :=
  box27686_30_gram2440_run0_eq

def box27686_30_gram2440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2440_run0 0 0 1 10 (142149976792583) false).map Grid.toRows)
def box27686_30_gram2440_left : Option (Grid 12) := box27686_30_gram2440_leftRows.map Grid.ofRows
theorem box27686_30_gram2440_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2440_run0 0 0 1 10 (142149976792583) false = box27686_30_gram2440_left := by decide +kernel

def box27686_30_gram2440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2440_run0 0 0 1 10 (142149976792583) true).map Grid.toRows)
def box27686_30_gram2440_right : Option (Grid 12) := box27686_30_gram2440_rightRows.map Grid.ofRows
theorem box27686_30_gram2440_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2440_run0 0 0 1 10 (142149976792583) true = box27686_30_gram2440_right := by decide +kernel

theorem box27686_30_gram2441_run : box27686_30_gram2440_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2440_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2440_left

def box27686_30_gram2441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2440_left 0 0 1 7 (-51781600320115) false).map Grid.toRows)
def box27686_30_gram2441_left : Option (Grid 12) := box27686_30_gram2441_leftRows.map Grid.ofRows
theorem box27686_30_gram2441_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2440_left 0 0 1 7 (-51781600320115) false = box27686_30_gram2441_left := by decide +kernel

def box27686_30_gram2441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2440_left 0 0 1 7 (-51781600320115) true).map Grid.toRows)
def box27686_30_gram2441_right : Option (Grid 12) := box27686_30_gram2441_rightRows.map Grid.ofRows
theorem box27686_30_gram2441_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2440_left 0 0 1 7 (-51781600320115) true = box27686_30_gram2441_right := by decide +kernel

def box27686_30_gram2442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2441_left.bind (run row27686Orientation.signs 6 0xa941954143a7a4715471a371))).map Grid.toRows)
def box27686_30_gram2442_run0 : Option (Grid 12) := box27686_30_gram2442_run0Rows.map Grid.ofRows
theorem box27686_30_gram2442_run0_eq : (box27686_30_gram2441_left.bind (run row27686Orientation.signs 6 0xa941954143a7a4715471a371)) = box27686_30_gram2442_run0 := by decide +kernel

theorem box27686_30_gram2442_run : box27686_30_gram2441_left.bind (run row27686Orientation.signs 6 0xa941954143a7a4715471a371) = box27686_30_gram2442_run0 :=
  box27686_30_gram2442_run0_eq

def box27686_30_gram2442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2442_run0 0 0 3 7 (33540154705774) false).map Grid.toRows)
def box27686_30_gram2442_left : Option (Grid 12) := box27686_30_gram2442_leftRows.map Grid.ofRows
theorem box27686_30_gram2442_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2442_run0 0 0 3 7 (33540154705774) false = box27686_30_gram2442_left := by decide +kernel

def box27686_30_gram2442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2442_run0 0 0 3 7 (33540154705774) true).map Grid.toRows)
def box27686_30_gram2442_right : Option (Grid 12) := box27686_30_gram2442_rightRows.map Grid.ofRows
theorem box27686_30_gram2442_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2442_run0 0 0 3 7 (33540154705774) true = box27686_30_gram2442_right := by decide +kernel

def box27686_30_gram2443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2442_left.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
def box27686_30_gram2443_run0 : Option (Grid 12) := box27686_30_gram2443_run0Rows.map Grid.ofRows
theorem box27686_30_gram2443_run0_eq : (box27686_30_gram2442_left.bind (run row27686Orientation.signs 1 0x9230)) = box27686_30_gram2443_run0 := by decide +kernel

theorem box27686_30_gram2443_run : box27686_30_gram2442_left.bind (run row27686Orientation.signs 1 0x9230) = box27686_30_gram2443_run0 :=
  box27686_30_gram2443_run0_eq

def box27686_30_gram2443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2443_run0 0 0 1 10 (130922616308685) false).map Grid.toRows)
def box27686_30_gram2443_left : Option (Grid 12) := box27686_30_gram2443_leftRows.map Grid.ofRows
theorem box27686_30_gram2443_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2443_run0 0 0 1 10 (130922616308685) false = box27686_30_gram2443_left := by decide +kernel

def box27686_30_gram2443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2443_run0 0 0 1 10 (130922616308685) true).map Grid.toRows)
def box27686_30_gram2443_right : Option (Grid 12) := box27686_30_gram2443_rightRows.map Grid.ofRows
theorem box27686_30_gram2443_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2443_run0 0 0 1 10 (130922616308685) true = box27686_30_gram2443_right := by decide +kernel

def box27686_30_gram2451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2443_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_30_gram2451_run0 : Option (Grid 12) := box27686_30_gram2451_run0Rows.map Grid.ofRows
theorem box27686_30_gram2451_run0_eq : (box27686_30_gram2443_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_30_gram2451_run0 := by decide +kernel

theorem box27686_30_gram2451_run : box27686_30_gram2443_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_30_gram2451_run0 :=
  box27686_30_gram2451_run0_eq

def box27686_30_gram2451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2451_run0 0 0 1 7 (-62734214503372) false).map Grid.toRows)
def box27686_30_gram2451_left : Option (Grid 12) := box27686_30_gram2451_leftRows.map Grid.ofRows
theorem box27686_30_gram2451_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2451_run0 0 0 1 7 (-62734214503372) false = box27686_30_gram2451_left := by decide +kernel

def box27686_30_gram2451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2451_run0 0 0 1 7 (-62734214503372) true).map Grid.toRows)
def box27686_30_gram2451_right : Option (Grid 12) := box27686_30_gram2451_rightRows.map Grid.ofRows
theorem box27686_30_gram2451_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2451_run0 0 0 1 7 (-62734214503372) true = box27686_30_gram2451_right := by decide +kernel

def box27686_30_gram2470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2442_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
def box27686_30_gram2470_run0 : Option (Grid 12) := box27686_30_gram2470_run0Rows.map Grid.ofRows
theorem box27686_30_gram2470_run0_eq : (box27686_30_gram2442_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_30_gram2470_run0 := by decide +kernel

theorem box27686_30_gram2470_run : box27686_30_gram2442_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_30_gram2470_run0 :=
  box27686_30_gram2470_run0_eq

def box27686_30_gram2470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2470_run0 0 0 1 10 (130922616308685) false).map Grid.toRows)
def box27686_30_gram2470_left : Option (Grid 12) := box27686_30_gram2470_leftRows.map Grid.ofRows
theorem box27686_30_gram2470_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2470_run0 0 0 1 10 (130922616308685) false = box27686_30_gram2470_left := by decide +kernel

def box27686_30_gram2470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2470_run0 0 0 1 10 (130922616308685) true).map Grid.toRows)
def box27686_30_gram2470_right : Option (Grid 12) := box27686_30_gram2470_rightRows.map Grid.ofRows
theorem box27686_30_gram2470_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2470_run0 0 0 1 10 (130922616308685) true = box27686_30_gram2470_right := by decide +kernel

theorem box27686_30_gram2478_run : box27686_30_gram2470_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2470_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2470_right

def box27686_30_gram2478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2470_right 0 0 1 7 (-62734214503372) false).map Grid.toRows)
def box27686_30_gram2478_left : Option (Grid 12) := box27686_30_gram2478_leftRows.map Grid.ofRows
theorem box27686_30_gram2478_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2470_right 0 0 1 7 (-62734214503372) false = box27686_30_gram2478_left := by decide +kernel

def box27686_30_gram2478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2470_right 0 0 1 7 (-62734214503372) true).map Grid.toRows)
def box27686_30_gram2478_right : Option (Grid 12) := box27686_30_gram2478_rightRows.map Grid.ofRows
theorem box27686_30_gram2478_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2470_right 0 0 1 7 (-62734214503372) true = box27686_30_gram2478_right := by decide +kernel

def box27686_30_gram2493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2441_right.bind (run row27686Orientation.signs 11 0x92302130632032102173213032102173607275a17031))).map Grid.toRows)
def box27686_30_gram2493_run0 : Option (Grid 12) := box27686_30_gram2493_run0Rows.map Grid.ofRows
theorem box27686_30_gram2493_run0_eq : (box27686_30_gram2441_right.bind (run row27686Orientation.signs 11 0x92302130632032102173213032102173607275a17031)) = box27686_30_gram2493_run0 := by decide +kernel

theorem box27686_30_gram2493_run : box27686_30_gram2441_right.bind (run row27686Orientation.signs 11 0x92302130632032102173213032102173607275a17031) = box27686_30_gram2493_run0 :=
  box27686_30_gram2493_run0_eq

def box27686_30_gram2493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2493_run0 0 0 3 7 (33540154705774) false).map Grid.toRows)
def box27686_30_gram2493_left : Option (Grid 12) := box27686_30_gram2493_leftRows.map Grid.ofRows
theorem box27686_30_gram2493_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2493_run0 0 0 3 7 (33540154705774) false = box27686_30_gram2493_left := by decide +kernel

def box27686_30_gram2493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2493_run0 0 0 3 7 (33540154705774) true).map Grid.toRows)
def box27686_30_gram2493_right : Option (Grid 12) := box27686_30_gram2493_rightRows.map Grid.ofRows
theorem box27686_30_gram2493_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2493_run0 0 0 3 7 (33540154705774) true = box27686_30_gram2493_right := by decide +kernel

def box27686_30_gram2494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2493_left.bind (run row27686Orientation.signs 10 0x765361522130321052732173a371537121303210))).map Grid.toRows)
def box27686_30_gram2494_run0 : Option (Grid 12) := box27686_30_gram2494_run0Rows.map Grid.ofRows
theorem box27686_30_gram2494_run0_eq : (box27686_30_gram2493_left.bind (run row27686Orientation.signs 10 0x765361522130321052732173a371537121303210)) = box27686_30_gram2494_run0 := by decide +kernel

theorem box27686_30_gram2494_run : box27686_30_gram2493_left.bind (run row27686Orientation.signs 10 0x765361522130321052732173a371537121303210) = box27686_30_gram2494_run0 :=
  box27686_30_gram2494_run0_eq

def box27686_30_gram2494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2494_run0 0 0 1 10 (130922616308685) false).map Grid.toRows)
def box27686_30_gram2494_left : Option (Grid 12) := box27686_30_gram2494_leftRows.map Grid.ofRows
theorem box27686_30_gram2494_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2494_run0 0 0 1 10 (130922616308685) false = box27686_30_gram2494_left := by decide +kernel

def box27686_30_gram2494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2494_run0 0 0 1 10 (130922616308685) true).map Grid.toRows)
def box27686_30_gram2494_right : Option (Grid 12) := box27686_30_gram2494_rightRows.map Grid.ofRows
theorem box27686_30_gram2494_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2494_run0 0 0 1 10 (130922616308685) true = box27686_30_gram2494_right := by decide +kernel

def box27686_30_gram2527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2493_right.bind (run row27686Orientation.signs 5 0x32102173213032102173))).map Grid.toRows)
def box27686_30_gram2527_run0 : Option (Grid 12) := box27686_30_gram2527_run0Rows.map Grid.ofRows
theorem box27686_30_gram2527_run0_eq : (box27686_30_gram2493_right.bind (run row27686Orientation.signs 5 0x32102173213032102173)) = box27686_30_gram2527_run0 := by decide +kernel

theorem box27686_30_gram2527_run : box27686_30_gram2493_right.bind (run row27686Orientation.signs 5 0x32102173213032102173) = box27686_30_gram2527_run0 :=
  box27686_30_gram2527_run0_eq

def box27686_30_gram2527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2527_run0 0 0 1 10 (130922616308685) false).map Grid.toRows)
def box27686_30_gram2527_left : Option (Grid 12) := box27686_30_gram2527_leftRows.map Grid.ofRows
theorem box27686_30_gram2527_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2527_run0 0 0 1 10 (130922616308685) false = box27686_30_gram2527_left := by decide +kernel

def box27686_30_gram2527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2527_run0 0 0 1 10 (130922616308685) true).map Grid.toRows)
def box27686_30_gram2527_right : Option (Grid 12) := box27686_30_gram2527_rightRows.map Grid.ofRows
theorem box27686_30_gram2527_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2527_run0 0 0 1 10 (130922616308685) true = box27686_30_gram2527_right := by decide +kernel

def box27686_30_gram2547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2527_right.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
def box27686_30_gram2547_run0 : Option (Grid 12) := box27686_30_gram2547_run0Rows.map Grid.ofRows
theorem box27686_30_gram2547_run0_eq : (box27686_30_gram2527_right.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_30_gram2547_run0 := by decide +kernel

theorem box27686_30_gram2547_run : box27686_30_gram2527_right.bind (run row27686Orientation.signs 1 0x54a1) = box27686_30_gram2547_run0 :=
  box27686_30_gram2547_run0_eq

def box27686_30_gram2547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2547_run0 0 0 1 7 (-40828986136859) false).map Grid.toRows)
def box27686_30_gram2547_left : Option (Grid 12) := box27686_30_gram2547_leftRows.map Grid.ofRows
theorem box27686_30_gram2547_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2547_run0 0 0 1 7 (-40828986136859) false = box27686_30_gram2547_left := by decide +kernel

def box27686_30_gram2547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2547_run0 0 0 1 7 (-40828986136859) true).map Grid.toRows)
def box27686_30_gram2547_right : Option (Grid 12) := box27686_30_gram2547_rightRows.map Grid.ofRows
theorem box27686_30_gram2547_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2547_run0 0 0 1 7 (-40828986136859) true = box27686_30_gram2547_right := by decide +kernel

theorem box27686_30_gram2574_run : box27686_30_gram2440_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2440_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2440_right

def box27686_30_gram2574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2440_right 0 0 1 7 (-51781600320115) false).map Grid.toRows)
def box27686_30_gram2574_left : Option (Grid 12) := box27686_30_gram2574_leftRows.map Grid.ofRows
theorem box27686_30_gram2574_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2440_right 0 0 1 7 (-51781600320115) false = box27686_30_gram2574_left := by decide +kernel

def box27686_30_gram2574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2440_right 0 0 1 7 (-51781600320115) true).map Grid.toRows)
def box27686_30_gram2574_right : Option (Grid 12) := box27686_30_gram2574_rightRows.map Grid.ofRows
theorem box27686_30_gram2574_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2440_right 0 0 1 7 (-51781600320115) true = box27686_30_gram2574_right := by decide +kernel

def box27686_30_gram2575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2574_left.bind (run row27686Orientation.signs 6 0x9230954143a7a4715471a371))).map Grid.toRows)
def box27686_30_gram2575_run0 : Option (Grid 12) := box27686_30_gram2575_run0Rows.map Grid.ofRows
theorem box27686_30_gram2575_run0_eq : (box27686_30_gram2574_left.bind (run row27686Orientation.signs 6 0x9230954143a7a4715471a371)) = box27686_30_gram2575_run0 := by decide +kernel

theorem box27686_30_gram2575_run : box27686_30_gram2574_left.bind (run row27686Orientation.signs 6 0x9230954143a7a4715471a371) = box27686_30_gram2575_run0 :=
  box27686_30_gram2575_run0_eq

def box27686_30_gram2575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2575_run0 0 0 3 7 (33540154705774) false).map Grid.toRows)
def box27686_30_gram2575_left : Option (Grid 12) := box27686_30_gram2575_leftRows.map Grid.ofRows
theorem box27686_30_gram2575_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2575_run0 0 0 3 7 (33540154705774) false = box27686_30_gram2575_left := by decide +kernel

def box27686_30_gram2575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2575_run0 0 0 3 7 (33540154705774) true).map Grid.toRows)
def box27686_30_gram2575_right : Option (Grid 12) := box27686_30_gram2575_rightRows.map Grid.ofRows
theorem box27686_30_gram2575_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2575_run0 0 0 3 7 (33540154705774) true = box27686_30_gram2575_right := by decide +kernel

def box27686_30_gram2585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2575_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_30_gram2585_run0 : Option (Grid 12) := box27686_30_gram2585_run0Rows.map Grid.ofRows
theorem box27686_30_gram2585_run0_eq : (box27686_30_gram2575_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_30_gram2585_run0 := by decide +kernel

theorem box27686_30_gram2585_run : box27686_30_gram2575_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_30_gram2585_run0 :=
  box27686_30_gram2585_run0_eq

def box27686_30_gram2585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2585_run0 0 0 1 10 (153377337276481) false).map Grid.toRows)
def box27686_30_gram2585_left : Option (Grid 12) := box27686_30_gram2585_leftRows.map Grid.ofRows
theorem box27686_30_gram2585_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2585_run0 0 0 1 10 (153377337276481) false = box27686_30_gram2585_left := by decide +kernel

def box27686_30_gram2585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2585_run0 0 0 1 10 (153377337276481) true).map Grid.toRows)
def box27686_30_gram2585_right : Option (Grid 12) := box27686_30_gram2585_rightRows.map Grid.ofRows
theorem box27686_30_gram2585_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2585_run0 0 0 1 10 (153377337276481) true = box27686_30_gram2585_right := by decide +kernel

theorem box27686_30_gram2615_run : box27686_30_gram2439_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2439_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2439_right

def box27686_30_gram2615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2439_right 0 0 1 10 (142149976792583) false).map Grid.toRows)
def box27686_30_gram2615_left : Option (Grid 12) := box27686_30_gram2615_leftRows.map Grid.ofRows
theorem box27686_30_gram2615_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2439_right 0 0 1 10 (142149976792583) false = box27686_30_gram2615_left := by decide +kernel

def box27686_30_gram2615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2439_right 0 0 1 10 (142149976792583) true).map Grid.toRows)
def box27686_30_gram2615_right : Option (Grid 12) := box27686_30_gram2615_rightRows.map Grid.ofRows
theorem box27686_30_gram2615_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2439_right 0 0 1 10 (142149976792583) true = box27686_30_gram2615_right := by decide +kernel

theorem box27686_30_gram2616_run : box27686_30_gram2615_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2615_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2615_left

def box27686_30_gram2616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2615_left 0 0 1 7 (-51781600320115) false).map Grid.toRows)
def box27686_30_gram2616_left : Option (Grid 12) := box27686_30_gram2616_leftRows.map Grid.ofRows
theorem box27686_30_gram2616_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2615_left 0 0 1 7 (-51781600320115) false = box27686_30_gram2616_left := by decide +kernel

def box27686_30_gram2616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2615_left 0 0 1 7 (-51781600320115) true).map Grid.toRows)
def box27686_30_gram2616_right : Option (Grid 12) := box27686_30_gram2616_rightRows.map Grid.ofRows
theorem box27686_30_gram2616_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2615_left 0 0 1 7 (-51781600320115) true = box27686_30_gram2616_right := by decide +kernel

theorem box27686_30_gram2617_run : box27686_30_gram2616_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2616_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2616_left

def box27686_30_gram2617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2616_left 0 0 3 7 (57003352704467) false).map Grid.toRows)
def box27686_30_gram2617_left : Option (Grid 12) := box27686_30_gram2617_leftRows.map Grid.ofRows
theorem box27686_30_gram2617_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2616_left 0 0 3 7 (57003352704467) false = box27686_30_gram2617_left := by decide +kernel

def box27686_30_gram2617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2616_left 0 0 3 7 (57003352704467) true).map Grid.toRows)
def box27686_30_gram2617_right : Option (Grid 12) := box27686_30_gram2617_rightRows.map Grid.ofRows
theorem box27686_30_gram2617_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2616_left 0 0 3 7 (57003352704467) true = box27686_30_gram2617_right := by decide +kernel

def box27686_30_gram2618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2617_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_30_gram2618_run0 : Option (Grid 12) := box27686_30_gram2618_run0Rows.map Grid.ofRows
theorem box27686_30_gram2618_run0_eq : (box27686_30_gram2617_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_30_gram2618_run0 := by decide +kernel

theorem box27686_30_gram2618_run : box27686_30_gram2617_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_30_gram2618_run0 :=
  box27686_30_gram2618_run0_eq

def box27686_30_gram2618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2618_run0 0 0 1 10 (130922616308685) false).map Grid.toRows)
def box27686_30_gram2618_left : Option (Grid 12) := box27686_30_gram2618_leftRows.map Grid.ofRows
theorem box27686_30_gram2618_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2618_run0 0 0 1 10 (130922616308685) false = box27686_30_gram2618_left := by decide +kernel

def box27686_30_gram2618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2618_run0 0 0 1 10 (130922616308685) true).map Grid.toRows)
def box27686_30_gram2618_right : Option (Grid 12) := box27686_30_gram2618_rightRows.map Grid.ofRows
theorem box27686_30_gram2618_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2618_run0 0 0 1 10 (130922616308685) true = box27686_30_gram2618_right := by decide +kernel

def box27686_30_gram2645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2617_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_30_gram2645_run0 : Option (Grid 12) := box27686_30_gram2645_run0Rows.map Grid.ofRows
theorem box27686_30_gram2645_run0_eq : (box27686_30_gram2617_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_30_gram2645_run0 := by decide +kernel

theorem box27686_30_gram2645_run : box27686_30_gram2617_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_30_gram2645_run0 :=
  box27686_30_gram2645_run0_eq

def box27686_30_gram2645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2645_run0 0 0 1 10 (130922616308685) false).map Grid.toRows)
def box27686_30_gram2645_left : Option (Grid 12) := box27686_30_gram2645_leftRows.map Grid.ofRows
theorem box27686_30_gram2645_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2645_run0 0 0 1 10 (130922616308685) false = box27686_30_gram2645_left := by decide +kernel

def box27686_30_gram2645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2645_run0 0 0 1 10 (130922616308685) true).map Grid.toRows)
def box27686_30_gram2645_right : Option (Grid 12) := box27686_30_gram2645_rightRows.map Grid.ofRows
theorem box27686_30_gram2645_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2645_run0 0 0 1 10 (130922616308685) true = box27686_30_gram2645_right := by decide +kernel

theorem box27686_30_gram2672_run : box27686_30_gram2616_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2616_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2616_right

def box27686_30_gram2672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2616_right 0 0 3 7 (57003352704467) false).map Grid.toRows)
def box27686_30_gram2672_left : Option (Grid 12) := box27686_30_gram2672_leftRows.map Grid.ofRows
theorem box27686_30_gram2672_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2616_right 0 0 3 7 (57003352704467) false = box27686_30_gram2672_left := by decide +kernel

def box27686_30_gram2672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2616_right 0 0 3 7 (57003352704467) true).map Grid.toRows)
def box27686_30_gram2672_right : Option (Grid 12) := box27686_30_gram2672_rightRows.map Grid.ofRows
theorem box27686_30_gram2672_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2616_right 0 0 3 7 (57003352704467) true = box27686_30_gram2672_right := by decide +kernel

def box27686_30_gram2673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2672_left.bind (run row27686Orientation.signs 13 0x2173321021732130321021733210217332102130321092302130))).map Grid.toRows)
def box27686_30_gram2673_run0 : Option (Grid 12) := box27686_30_gram2673_run0Rows.map Grid.ofRows
theorem box27686_30_gram2673_run0_eq : (box27686_30_gram2672_left.bind (run row27686Orientation.signs 13 0x2173321021732130321021733210217332102130321092302130)) = box27686_30_gram2673_run0 := by decide +kernel

theorem box27686_30_gram2673_run : box27686_30_gram2672_left.bind (run row27686Orientation.signs 13 0x2173321021732130321021733210217332102130321092302130) = box27686_30_gram2673_run0 :=
  box27686_30_gram2673_run0_eq

def box27686_30_gram2673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2673_run0 0 0 1 10 (130922616308685) false).map Grid.toRows)
def box27686_30_gram2673_left : Option (Grid 12) := box27686_30_gram2673_leftRows.map Grid.ofRows
theorem box27686_30_gram2673_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2673_run0 0 0 1 10 (130922616308685) false = box27686_30_gram2673_left := by decide +kernel

def box27686_30_gram2673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2673_run0 0 0 1 10 (130922616308685) true).map Grid.toRows)
def box27686_30_gram2673_right : Option (Grid 12) := box27686_30_gram2673_rightRows.map Grid.ofRows
theorem box27686_30_gram2673_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2673_run0 0 0 1 10 (130922616308685) true = box27686_30_gram2673_right := by decide +kernel

def box27686_30_gram2693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2673_right.bind (run row27686Orientation.signs 12 0x321021732130321043a7637275a154a1a471a37121303210))).map Grid.toRows)
def box27686_30_gram2693_run0 : Option (Grid 12) := box27686_30_gram2693_run0Rows.map Grid.ofRows
theorem box27686_30_gram2693_run0_eq : (box27686_30_gram2673_right.bind (run row27686Orientation.signs 12 0x321021732130321043a7637275a154a1a471a37121303210)) = box27686_30_gram2693_run0 := by decide +kernel

theorem box27686_30_gram2693_run : box27686_30_gram2673_right.bind (run row27686Orientation.signs 12 0x321021732130321043a7637275a154a1a471a37121303210) = box27686_30_gram2693_run0 :=
  box27686_30_gram2693_run0_eq

def box27686_30_gram2693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2693_run0 0 0 1 7 (-40828986136859) false).map Grid.toRows)
def box27686_30_gram2693_left : Option (Grid 12) := box27686_30_gram2693_leftRows.map Grid.ofRows
theorem box27686_30_gram2693_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2693_run0 0 0 1 7 (-40828986136859) false = box27686_30_gram2693_left := by decide +kernel

def box27686_30_gram2693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2693_run0 0 0 1 7 (-40828986136859) true).map Grid.toRows)
def box27686_30_gram2693_right : Option (Grid 12) := box27686_30_gram2693_rightRows.map Grid.ofRows
theorem box27686_30_gram2693_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2693_run0 0 0 1 7 (-40828986136859) true = box27686_30_gram2693_right := by decide +kernel

def box27686_30_gram2720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2672_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_30_gram2720_run0 : Option (Grid 12) := box27686_30_gram2720_run0Rows.map Grid.ofRows
theorem box27686_30_gram2720_run0_eq : (box27686_30_gram2672_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_30_gram2720_run0 := by decide +kernel

theorem box27686_30_gram2720_run : box27686_30_gram2672_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_30_gram2720_run0 :=
  box27686_30_gram2720_run0_eq

def box27686_30_gram2720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2720_run0 0 0 1 10 (130922616308685) false).map Grid.toRows)
def box27686_30_gram2720_left : Option (Grid 12) := box27686_30_gram2720_leftRows.map Grid.ofRows
theorem box27686_30_gram2720_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2720_run0 0 0 1 10 (130922616308685) false = box27686_30_gram2720_left := by decide +kernel

def box27686_30_gram2720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2720_run0 0 0 1 10 (130922616308685) true).map Grid.toRows)
def box27686_30_gram2720_right : Option (Grid 12) := box27686_30_gram2720_rightRows.map Grid.ofRows
theorem box27686_30_gram2720_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2720_run0 0 0 1 10 (130922616308685) true = box27686_30_gram2720_right := by decide +kernel

theorem box27686_30_gram2757_run : box27686_30_gram2615_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2615_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2615_right

def box27686_30_gram2757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2615_right 0 0 1 7 (-51781600320115) false).map Grid.toRows)
def box27686_30_gram2757_left : Option (Grid 12) := box27686_30_gram2757_leftRows.map Grid.ofRows
theorem box27686_30_gram2757_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2615_right 0 0 1 7 (-51781600320115) false = box27686_30_gram2757_left := by decide +kernel

def box27686_30_gram2757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2615_right 0 0 1 7 (-51781600320115) true).map Grid.toRows)
def box27686_30_gram2757_right : Option (Grid 12) := box27686_30_gram2757_rightRows.map Grid.ofRows
theorem box27686_30_gram2757_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2615_right 0 0 1 7 (-51781600320115) true = box27686_30_gram2757_right := by decide +kernel

def box27686_30_gram2758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2757_left.bind (run row27686Orientation.signs 2 0xa4717031))).map Grid.toRows)
def box27686_30_gram2758_run0 : Option (Grid 12) := box27686_30_gram2758_run0Rows.map Grid.ofRows
theorem box27686_30_gram2758_run0_eq : (box27686_30_gram2757_left.bind (run row27686Orientation.signs 2 0xa4717031)) = box27686_30_gram2758_run0 := by decide +kernel

theorem box27686_30_gram2758_run : box27686_30_gram2757_left.bind (run row27686Orientation.signs 2 0xa4717031) = box27686_30_gram2758_run0 :=
  box27686_30_gram2758_run0_eq

def box27686_30_gram2758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2758_run0 0 0 3 7 (57003352704467) false).map Grid.toRows)
def box27686_30_gram2758_left : Option (Grid 12) := box27686_30_gram2758_leftRows.map Grid.ofRows
theorem box27686_30_gram2758_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2758_run0 0 0 3 7 (57003352704467) false = box27686_30_gram2758_left := by decide +kernel

def box27686_30_gram2758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2758_run0 0 0 3 7 (57003352704467) true).map Grid.toRows)
def box27686_30_gram2758_right : Option (Grid 12) := box27686_30_gram2758_rightRows.map Grid.ofRows
theorem box27686_30_gram2758_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2758_run0 0 0 3 7 (57003352704467) true = box27686_30_gram2758_right := by decide +kernel

def box27686_30_gram2759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2758_left.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
def box27686_30_gram2759_run0 : Option (Grid 12) := box27686_30_gram2759_run0Rows.map Grid.ofRows
theorem box27686_30_gram2759_run0_eq : (box27686_30_gram2758_left.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_30_gram2759_run0 := by decide +kernel

theorem box27686_30_gram2759_run : box27686_30_gram2758_left.bind (run row27686Orientation.signs 2 0x92303270) = box27686_30_gram2759_run0 :=
  box27686_30_gram2759_run0_eq

def box27686_30_gram2759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2759_run0 0 0 1 10 (153377337276481) false).map Grid.toRows)
def box27686_30_gram2759_left : Option (Grid 12) := box27686_30_gram2759_leftRows.map Grid.ofRows
theorem box27686_30_gram2759_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2759_run0 0 0 1 10 (153377337276481) false = box27686_30_gram2759_left := by decide +kernel

def box27686_30_gram2759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2759_run0 0 0 1 10 (153377337276481) true).map Grid.toRows)
def box27686_30_gram2759_right : Option (Grid 12) := box27686_30_gram2759_rightRows.map Grid.ofRows
theorem box27686_30_gram2759_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2759_run0 0 0 1 10 (153377337276481) true = box27686_30_gram2759_right := by decide +kernel

theorem box27686_30_gram2760_run : box27686_30_gram2759_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2759_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2759_left

def box27686_30_gram2760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2759_left 0 0 1 7 (-62734214503372) false).map Grid.toRows)
def box27686_30_gram2760_left : Option (Grid 12) := box27686_30_gram2760_leftRows.map Grid.ofRows
theorem box27686_30_gram2760_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2759_left 0 0 1 7 (-62734214503372) false = box27686_30_gram2760_left := by decide +kernel

def box27686_30_gram2760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2759_left 0 0 1 7 (-62734214503372) true).map Grid.toRows)
def box27686_30_gram2760_right : Option (Grid 12) := box27686_30_gram2760_rightRows.map Grid.ofRows
theorem box27686_30_gram2760_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2759_left 0 0 1 7 (-62734214503372) true = box27686_30_gram2760_right := by decide +kernel

def box27686_30_gram2784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2758_right.bind (run row27686Orientation.signs 4 0x923043a7a3713270))).map Grid.toRows)
def box27686_30_gram2784_run0 : Option (Grid 12) := box27686_30_gram2784_run0Rows.map Grid.ofRows
theorem box27686_30_gram2784_run0_eq : (box27686_30_gram2758_right.bind (run row27686Orientation.signs 4 0x923043a7a3713270)) = box27686_30_gram2784_run0 := by decide +kernel

theorem box27686_30_gram2784_run : box27686_30_gram2758_right.bind (run row27686Orientation.signs 4 0x923043a7a3713270) = box27686_30_gram2784_run0 :=
  box27686_30_gram2784_run0_eq

def box27686_30_gram2784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2784_run0 0 0 1 10 (153377337276481) false).map Grid.toRows)
def box27686_30_gram2784_left : Option (Grid 12) := box27686_30_gram2784_leftRows.map Grid.ofRows
theorem box27686_30_gram2784_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2784_run0 0 0 1 10 (153377337276481) false = box27686_30_gram2784_left := by decide +kernel

def box27686_30_gram2784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2784_run0 0 0 1 10 (153377337276481) true).map Grid.toRows)
def box27686_30_gram2784_right : Option (Grid 12) := box27686_30_gram2784_rightRows.map Grid.ofRows
theorem box27686_30_gram2784_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2784_run0 0 0 1 10 (153377337276481) true = box27686_30_gram2784_right := by decide +kernel

theorem box27686_30_gram2785_run : box27686_30_gram2784_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2784_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2784_left

def box27686_30_gram2785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2784_left 0 0 1 7 (-62734214503372) false).map Grid.toRows)
def box27686_30_gram2785_left : Option (Grid 12) := box27686_30_gram2785_leftRows.map Grid.ofRows
theorem box27686_30_gram2785_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2784_left 0 0 1 7 (-62734214503372) false = box27686_30_gram2785_left := by decide +kernel

def box27686_30_gram2785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2784_left 0 0 1 7 (-62734214503372) true).map Grid.toRows)
def box27686_30_gram2785_right : Option (Grid 12) := box27686_30_gram2785_rightRows.map Grid.ofRows
theorem box27686_30_gram2785_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2784_left 0 0 1 7 (-62734214503372) true = box27686_30_gram2785_right := by decide +kernel

def box27686_30_gram2813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2757_right.bind (run row27686Orientation.signs 4 0x92303270a4717031))).map Grid.toRows)
def box27686_30_gram2813_run0 : Option (Grid 12) := box27686_30_gram2813_run0Rows.map Grid.ofRows
theorem box27686_30_gram2813_run0_eq : (box27686_30_gram2757_right.bind (run row27686Orientation.signs 4 0x92303270a4717031)) = box27686_30_gram2813_run0 := by decide +kernel

theorem box27686_30_gram2813_run : box27686_30_gram2757_right.bind (run row27686Orientation.signs 4 0x92303270a4717031) = box27686_30_gram2813_run0 :=
  box27686_30_gram2813_run0_eq

def box27686_30_gram2813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2813_run0 0 0 3 7 (57003352704467) false).map Grid.toRows)
def box27686_30_gram2813_left : Option (Grid 12) := box27686_30_gram2813_leftRows.map Grid.ofRows
theorem box27686_30_gram2813_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2813_run0 0 0 3 7 (57003352704467) false = box27686_30_gram2813_left := by decide +kernel

def box27686_30_gram2813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2813_run0 0 0 3 7 (57003352704467) true).map Grid.toRows)
def box27686_30_gram2813_right : Option (Grid 12) := box27686_30_gram2813_rightRows.map Grid.ofRows
theorem box27686_30_gram2813_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2813_run0 0 0 3 7 (57003352704467) true = box27686_30_gram2813_right := by decide +kernel

theorem box27686_30_gram2845_run : box27686_30_gram2195_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2195_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2195_right

def box27686_30_gram2845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2195_right 0 0 1 10 (164604697760379) false).map Grid.toRows)
def box27686_30_gram2845_left : Option (Grid 12) := box27686_30_gram2845_leftRows.map Grid.ofRows
theorem box27686_30_gram2845_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2195_right 0 0 1 10 (164604697760379) false = box27686_30_gram2845_left := by decide +kernel

def box27686_30_gram2845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2195_right 0 0 1 10 (164604697760379) true).map Grid.toRows)
def box27686_30_gram2845_right : Option (Grid 12) := box27686_30_gram2845_rightRows.map Grid.ofRows
theorem box27686_30_gram2845_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2195_right 0 0 1 10 (164604697760379) true = box27686_30_gram2845_right := by decide +kernel

theorem box27686_30_gram2846_run : box27686_30_gram2845_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2845_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2845_left

def box27686_30_gram2846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2845_left 0 0 1 7 (-73686828686628) false).map Grid.toRows)
def box27686_30_gram2846_left : Option (Grid 12) := box27686_30_gram2846_leftRows.map Grid.ofRows
theorem box27686_30_gram2846_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2845_left 0 0 1 7 (-73686828686628) false = box27686_30_gram2846_left := by decide +kernel

def box27686_30_gram2846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2845_left 0 0 1 7 (-73686828686628) true).map Grid.toRows)
def box27686_30_gram2846_right : Option (Grid 12) := box27686_30_gram2846_rightRows.map Grid.ofRows
theorem box27686_30_gram2846_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2845_left 0 0 1 7 (-73686828686628) true = box27686_30_gram2846_right := by decide +kernel

def box27686_30_gram2847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2846_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
def box27686_30_gram2847_run0 : Option (Grid 12) := box27686_30_gram2847_run0Rows.map Grid.ofRows
theorem box27686_30_gram2847_run0_eq : (box27686_30_gram2846_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_30_gram2847_run0 := by decide +kernel

theorem box27686_30_gram2847_run : box27686_30_gram2846_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_30_gram2847_run0 :=
  box27686_30_gram2847_run0_eq

def box27686_30_gram2847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2847_run0 0 0 3 7 (92198149702507) false).map Grid.toRows)
def box27686_30_gram2847_left : Option (Grid 12) := box27686_30_gram2847_leftRows.map Grid.ofRows
theorem box27686_30_gram2847_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2847_run0 0 0 3 7 (92198149702507) false = box27686_30_gram2847_left := by decide +kernel

def box27686_30_gram2847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2847_run0 0 0 3 7 (92198149702507) true).map Grid.toRows)
def box27686_30_gram2847_right : Option (Grid 12) := box27686_30_gram2847_rightRows.map Grid.ofRows
theorem box27686_30_gram2847_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2847_run0 0 0 3 7 (92198149702507) true = box27686_30_gram2847_right := by decide +kernel

theorem box27686_30_gram2848_run : box27686_30_gram2847_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2847_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2847_left

def box27686_30_gram2848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2847_left 0 0 1 10 (142149976792583) false).map Grid.toRows)
def box27686_30_gram2848_left : Option (Grid 12) := box27686_30_gram2848_leftRows.map Grid.ofRows
theorem box27686_30_gram2848_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2847_left 0 0 1 10 (142149976792583) false = box27686_30_gram2848_left := by decide +kernel

def box27686_30_gram2848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2847_left 0 0 1 10 (142149976792583) true).map Grid.toRows)
def box27686_30_gram2848_right : Option (Grid 12) := box27686_30_gram2848_rightRows.map Grid.ofRows
theorem box27686_30_gram2848_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2847_left 0 0 1 10 (142149976792583) true = box27686_30_gram2848_right := by decide +kernel

theorem box27686_30_gram2849_run : box27686_30_gram2848_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2848_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2848_left

def box27686_30_gram2849_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2848_left 0 0 1 7 (-95592057053141) false).map Grid.toRows)
def box27686_30_gram2849_left : Option (Grid 12) := box27686_30_gram2849_leftRows.map Grid.ofRows
theorem box27686_30_gram2849_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2848_left 0 0 1 7 (-95592057053141) false = box27686_30_gram2849_left := by decide +kernel

def box27686_30_gram2849_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2848_left 0 0 1 7 (-95592057053141) true).map Grid.toRows)
def box27686_30_gram2849_right : Option (Grid 12) := box27686_30_gram2849_rightRows.map Grid.ofRows
theorem box27686_30_gram2849_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2848_left 0 0 1 7 (-95592057053141) true = box27686_30_gram2849_right := by decide +kernel

def box27686_30_gram2851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2849_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_30_gram2851_run0 : Option (Grid 12) := box27686_30_gram2851_run0Rows.map Grid.ofRows
theorem box27686_30_gram2851_run0_eq : (box27686_30_gram2849_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_30_gram2851_run0 := by decide +kernel

theorem box27686_30_gram2851_run : box27686_30_gram2849_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_30_gram2851_run0 :=
  box27686_30_gram2851_run0_eq

def box27686_30_gram2851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2851_run0 0 0 3 7 (80466550703160) false).map Grid.toRows)
def box27686_30_gram2851_left : Option (Grid 12) := box27686_30_gram2851_leftRows.map Grid.ofRows
theorem box27686_30_gram2851_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2851_run0 0 0 3 7 (80466550703160) false = box27686_30_gram2851_left := by decide +kernel

def box27686_30_gram2851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2851_run0 0 0 3 7 (80466550703160) true).map Grid.toRows)
def box27686_30_gram2851_right : Option (Grid 12) := box27686_30_gram2851_rightRows.map Grid.ofRows
theorem box27686_30_gram2851_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2851_run0 0 0 3 7 (80466550703160) true = box27686_30_gram2851_right := by decide +kernel

theorem box27686_30_gram2894_run : box27686_30_gram2846_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2846_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2846_right

def box27686_30_gram2894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2846_right 0 0 3 7 (92198149702507) false).map Grid.toRows)
def box27686_30_gram2894_left : Option (Grid 12) := box27686_30_gram2894_leftRows.map Grid.ofRows
theorem box27686_30_gram2894_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2846_right 0 0 3 7 (92198149702507) false = box27686_30_gram2894_left := by decide +kernel

def box27686_30_gram2894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2846_right 0 0 3 7 (92198149702507) true).map Grid.toRows)
def box27686_30_gram2894_right : Option (Grid 12) := box27686_30_gram2894_rightRows.map Grid.ofRows
theorem box27686_30_gram2894_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2846_right 0 0 3 7 (92198149702507) true = box27686_30_gram2894_right := by decide +kernel

theorem box27686_30_gram2895_run : box27686_30_gram2894_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2894_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2894_left

def box27686_30_gram2895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2894_left 0 0 1 10 (142149976792583) false).map Grid.toRows)
def box27686_30_gram2895_left : Option (Grid 12) := box27686_30_gram2895_leftRows.map Grid.ofRows
theorem box27686_30_gram2895_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2894_left 0 0 1 10 (142149976792583) false = box27686_30_gram2895_left := by decide +kernel

def box27686_30_gram2895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2894_left 0 0 1 10 (142149976792583) true).map Grid.toRows)
def box27686_30_gram2895_right : Option (Grid 12) := box27686_30_gram2895_rightRows.map Grid.ofRows
theorem box27686_30_gram2895_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2894_left 0 0 1 10 (142149976792583) true = box27686_30_gram2895_right := by decide +kernel

theorem box27686_30_gram2896_run : box27686_30_gram2895_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2895_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2895_left

def box27686_30_gram2896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2895_left 0 0 1 7 (-51781600320115) false).map Grid.toRows)
def box27686_30_gram2896_left : Option (Grid 12) := box27686_30_gram2896_leftRows.map Grid.ofRows
theorem box27686_30_gram2896_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2895_left 0 0 1 7 (-51781600320115) false = box27686_30_gram2896_left := by decide +kernel

def box27686_30_gram2896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2895_left 0 0 1 7 (-51781600320115) true).map Grid.toRows)
def box27686_30_gram2896_right : Option (Grid 12) := box27686_30_gram2896_rightRows.map Grid.ofRows
theorem box27686_30_gram2896_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2895_left 0 0 1 7 (-51781600320115) true = box27686_30_gram2896_right := by decide +kernel

theorem box27686_30_gram2897_run : box27686_30_gram2896_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2896_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2896_left

def box27686_30_gram2897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2896_left 0 0 3 7 (80466550703160) false).map Grid.toRows)
def box27686_30_gram2897_left : Option (Grid 12) := box27686_30_gram2897_leftRows.map Grid.ofRows
theorem box27686_30_gram2897_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2896_left 0 0 3 7 (80466550703160) false = box27686_30_gram2897_left := by decide +kernel

def box27686_30_gram2897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2896_left 0 0 3 7 (80466550703160) true).map Grid.toRows)
def box27686_30_gram2897_right : Option (Grid 12) := box27686_30_gram2897_rightRows.map Grid.ofRows
theorem box27686_30_gram2897_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2896_left 0 0 3 7 (80466550703160) true = box27686_30_gram2897_right := by decide +kernel

theorem box27686_30_gram2898_run : box27686_30_gram2897_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2897_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2897_left

def box27686_30_gram2898_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2897_left 0 0 1 10 (130922616308685) false).map Grid.toRows)
def box27686_30_gram2898_left : Option (Grid 12) := box27686_30_gram2898_leftRows.map Grid.ofRows
theorem box27686_30_gram2898_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2897_left 0 0 1 10 (130922616308685) false = box27686_30_gram2898_left := by decide +kernel

def box27686_30_gram2898_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2897_left 0 0 1 10 (130922616308685) true).map Grid.toRows)
def box27686_30_gram2898_right : Option (Grid 12) := box27686_30_gram2898_rightRows.map Grid.ofRows
theorem box27686_30_gram2898_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2897_left 0 0 1 10 (130922616308685) true = box27686_30_gram2898_right := by decide +kernel

theorem box27686_30_gram2929_run : box27686_30_gram2897_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2897_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2897_right

def box27686_30_gram2929_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2897_right 0 0 1 10 (130922616308685) false).map Grid.toRows)
def box27686_30_gram2929_left : Option (Grid 12) := box27686_30_gram2929_leftRows.map Grid.ofRows
theorem box27686_30_gram2929_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2897_right 0 0 1 10 (130922616308685) false = box27686_30_gram2929_left := by decide +kernel

def box27686_30_gram2929_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2897_right 0 0 1 10 (130922616308685) true).map Grid.toRows)
def box27686_30_gram2929_right : Option (Grid 12) := box27686_30_gram2929_rightRows.map Grid.ofRows
theorem box27686_30_gram2929_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2897_right 0 0 1 10 (130922616308685) true = box27686_30_gram2929_right := by decide +kernel

theorem box27686_30_gram2958_run : box27686_30_gram2896_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2896_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2896_right

def box27686_30_gram2958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2896_right 0 0 3 7 (80466550703160) false).map Grid.toRows)
def box27686_30_gram2958_left : Option (Grid 12) := box27686_30_gram2958_leftRows.map Grid.ofRows
theorem box27686_30_gram2958_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2896_right 0 0 3 7 (80466550703160) false = box27686_30_gram2958_left := by decide +kernel

def box27686_30_gram2958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2896_right 0 0 3 7 (80466550703160) true).map Grid.toRows)
def box27686_30_gram2958_right : Option (Grid 12) := box27686_30_gram2958_rightRows.map Grid.ofRows
theorem box27686_30_gram2958_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2896_right 0 0 3 7 (80466550703160) true = box27686_30_gram2958_right := by decide +kernel

theorem box27686_30_gram2959_run : box27686_30_gram2958_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2958_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2958_left

def box27686_30_gram2959_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2958_left 0 0 1 10 (130922616308685) false).map Grid.toRows)
def box27686_30_gram2959_left : Option (Grid 12) := box27686_30_gram2959_leftRows.map Grid.ofRows
theorem box27686_30_gram2959_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2958_left 0 0 1 10 (130922616308685) false = box27686_30_gram2959_left := by decide +kernel

def box27686_30_gram2959_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2958_left 0 0 1 10 (130922616308685) true).map Grid.toRows)
def box27686_30_gram2959_right : Option (Grid 12) := box27686_30_gram2959_rightRows.map Grid.ofRows
theorem box27686_30_gram2959_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2958_left 0 0 1 10 (130922616308685) true = box27686_30_gram2959_right := by decide +kernel

theorem box27686_30_gram3005_run : box27686_30_gram2895_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2895_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2895_right

def box27686_30_gram3005_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2895_right 0 0 1 7 (-51781600320115) false).map Grid.toRows)
def box27686_30_gram3005_left : Option (Grid 12) := box27686_30_gram3005_leftRows.map Grid.ofRows
theorem box27686_30_gram3005_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2895_right 0 0 1 7 (-51781600320115) false = box27686_30_gram3005_left := by decide +kernel

def box27686_30_gram3005_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2895_right 0 0 1 7 (-51781600320115) true).map Grid.toRows)
def box27686_30_gram3005_right : Option (Grid 12) := box27686_30_gram3005_rightRows.map Grid.ofRows
theorem box27686_30_gram3005_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2895_right 0 0 1 7 (-51781600320115) true = box27686_30_gram3005_right := by decide +kernel

theorem box27686_30_gram3006_run : box27686_30_gram3005_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram3005_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram3005_left

def box27686_30_gram3006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3005_left 0 0 3 7 (80466550703160) false).map Grid.toRows)
def box27686_30_gram3006_left : Option (Grid 12) := box27686_30_gram3006_leftRows.map Grid.ofRows
theorem box27686_30_gram3006_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3005_left 0 0 3 7 (80466550703160) false = box27686_30_gram3006_left := by decide +kernel

def box27686_30_gram3006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3005_left 0 0 3 7 (80466550703160) true).map Grid.toRows)
def box27686_30_gram3006_right : Option (Grid 12) := box27686_30_gram3006_rightRows.map Grid.ofRows
theorem box27686_30_gram3006_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3005_left 0 0 3 7 (80466550703160) true = box27686_30_gram3006_right := by decide +kernel

def box27686_30_gram3007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3006_left.bind (run row27686Orientation.signs 2 0xa3717031))).map Grid.toRows)
def box27686_30_gram3007_run0 : Option (Grid 12) := box27686_30_gram3007_run0Rows.map Grid.ofRows
theorem box27686_30_gram3007_run0_eq : (box27686_30_gram3006_left.bind (run row27686Orientation.signs 2 0xa3717031)) = box27686_30_gram3007_run0 := by decide +kernel

theorem box27686_30_gram3007_run : box27686_30_gram3006_left.bind (run row27686Orientation.signs 2 0xa3717031) = box27686_30_gram3007_run0 :=
  box27686_30_gram3007_run0_eq

def box27686_30_gram3007_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3007_run0 0 0 1 10 (153377337276481) false).map Grid.toRows)
def box27686_30_gram3007_left : Option (Grid 12) := box27686_30_gram3007_leftRows.map Grid.ofRows
theorem box27686_30_gram3007_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3007_run0 0 0 1 10 (153377337276481) false = box27686_30_gram3007_left := by decide +kernel

def box27686_30_gram3007_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3007_run0 0 0 1 10 (153377337276481) true).map Grid.toRows)
def box27686_30_gram3007_right : Option (Grid 12) := box27686_30_gram3007_rightRows.map Grid.ofRows
theorem box27686_30_gram3007_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3007_run0 0 0 1 10 (153377337276481) true = box27686_30_gram3007_right := by decide +kernel

def box27686_30_gram3032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3006_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
def box27686_30_gram3032_run0 : Option (Grid 12) := box27686_30_gram3032_run0Rows.map Grid.ofRows
theorem box27686_30_gram3032_run0_eq : (box27686_30_gram3006_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_30_gram3032_run0 := by decide +kernel

theorem box27686_30_gram3032_run : box27686_30_gram3006_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_30_gram3032_run0 :=
  box27686_30_gram3032_run0_eq

def box27686_30_gram3032_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3032_run0 0 0 1 10 (153377337276481) false).map Grid.toRows)
def box27686_30_gram3032_left : Option (Grid 12) := box27686_30_gram3032_leftRows.map Grid.ofRows
theorem box27686_30_gram3032_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3032_run0 0 0 1 10 (153377337276481) false = box27686_30_gram3032_left := by decide +kernel

def box27686_30_gram3032_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3032_run0 0 0 1 10 (153377337276481) true).map Grid.toRows)
def box27686_30_gram3032_right : Option (Grid 12) := box27686_30_gram3032_rightRows.map Grid.ofRows
theorem box27686_30_gram3032_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3032_run0 0 0 1 10 (153377337276481) true = box27686_30_gram3032_right := by decide +kernel

theorem box27686_30_gram3064_run : box27686_30_gram2894_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2894_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2894_right

def box27686_30_gram3064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2894_right 0 0 1 10 (142149976792583) false).map Grid.toRows)
def box27686_30_gram3064_left : Option (Grid 12) := box27686_30_gram3064_leftRows.map Grid.ofRows
theorem box27686_30_gram3064_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2894_right 0 0 1 10 (142149976792583) false = box27686_30_gram3064_left := by decide +kernel

def box27686_30_gram3064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2894_right 0 0 1 10 (142149976792583) true).map Grid.toRows)
def box27686_30_gram3064_right : Option (Grid 12) := box27686_30_gram3064_rightRows.map Grid.ofRows
theorem box27686_30_gram3064_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2894_right 0 0 1 10 (142149976792583) true = box27686_30_gram3064_right := by decide +kernel

theorem box27686_30_gram3065_run : box27686_30_gram3064_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram3064_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram3064_left

def box27686_30_gram3065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3064_left 0 0 1 7 (-51781600320115) false).map Grid.toRows)
def box27686_30_gram3065_left : Option (Grid 12) := box27686_30_gram3065_leftRows.map Grid.ofRows
theorem box27686_30_gram3065_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3064_left 0 0 1 7 (-51781600320115) false = box27686_30_gram3065_left := by decide +kernel

def box27686_30_gram3065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3064_left 0 0 1 7 (-51781600320115) true).map Grid.toRows)
def box27686_30_gram3065_right : Option (Grid 12) := box27686_30_gram3065_rightRows.map Grid.ofRows
theorem box27686_30_gram3065_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3064_left 0 0 1 7 (-51781600320115) true = box27686_30_gram3065_right := by decide +kernel

def box27686_30_gram3066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3065_left.bind (run row27686Orientation.signs 2 0x75a13271))).map Grid.toRows)
def box27686_30_gram3066_run0 : Option (Grid 12) := box27686_30_gram3066_run0Rows.map Grid.ofRows
theorem box27686_30_gram3066_run0_eq : (box27686_30_gram3065_left.bind (run row27686Orientation.signs 2 0x75a13271)) = box27686_30_gram3066_run0 := by decide +kernel

theorem box27686_30_gram3066_run : box27686_30_gram3065_left.bind (run row27686Orientation.signs 2 0x75a13271) = box27686_30_gram3066_run0 :=
  box27686_30_gram3066_run0_eq

def box27686_30_gram3066_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3066_run0 0 0 3 7 (103929748701853) false).map Grid.toRows)
def box27686_30_gram3066_left : Option (Grid 12) := box27686_30_gram3066_leftRows.map Grid.ofRows
theorem box27686_30_gram3066_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3066_run0 0 0 3 7 (103929748701853) false = box27686_30_gram3066_left := by decide +kernel

def box27686_30_gram3066_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3066_run0 0 0 3 7 (103929748701853) true).map Grid.toRows)
def box27686_30_gram3066_right : Option (Grid 12) := box27686_30_gram3066_rightRows.map Grid.ofRows
theorem box27686_30_gram3066_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3066_run0 0 0 3 7 (103929748701853) true = box27686_30_gram3066_right := by decide +kernel

def box27686_30_gram3140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1152_right.bind (run row27686Orientation.signs 10 0x3210713221303210923021303210213070933271))).map Grid.toRows)
def box27686_30_gram3140_run0 : Option (Grid 12) := box27686_30_gram3140_run0Rows.map Grid.ofRows
theorem box27686_30_gram3140_run0_eq : (box27686_30_gram1152_right.bind (run row27686Orientation.signs 10 0x3210713221303210923021303210213070933271)) = box27686_30_gram3140_run0 := by decide +kernel

theorem box27686_30_gram3140_run : box27686_30_gram1152_right.bind (run row27686Orientation.signs 10 0x3210713221303210923021303210213070933271) = box27686_30_gram3140_run0 :=
  box27686_30_gram3140_run0_eq

def box27686_30_gram3140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3140_run0 0 0 1 10 (119695255824787) false).map Grid.toRows)
def box27686_30_gram3140_left : Option (Grid 12) := box27686_30_gram3140_leftRows.map Grid.ofRows
theorem box27686_30_gram3140_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3140_run0 0 0 1 10 (119695255824787) false = box27686_30_gram3140_left := by decide +kernel

def box27686_30_gram3140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3140_run0 0 0 1 10 (119695255824787) true).map Grid.toRows)
def box27686_30_gram3140_right : Option (Grid 12) := box27686_30_gram3140_rightRows.map Grid.ofRows
theorem box27686_30_gram3140_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3140_run0 0 0 1 10 (119695255824787) true = box27686_30_gram3140_right := by decide +kernel

theorem box27686_30_gram3141_run : box27686_30_gram3140_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram3140_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram3140_left

def box27686_30_gram3141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3140_left 0 0 3 7 (162587743698586) false).map Grid.toRows)
def box27686_30_gram3141_left : Option (Grid 12) := box27686_30_gram3141_leftRows.map Grid.ofRows
theorem box27686_30_gram3141_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3140_left 0 0 3 7 (162587743698586) false = box27686_30_gram3141_left := by decide +kernel

def box27686_30_gram3141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3140_left 0 0 3 7 (162587743698586) true).map Grid.toRows)
def box27686_30_gram3141_right : Option (Grid 12) := box27686_30_gram3141_rightRows.map Grid.ofRows
theorem box27686_30_gram3141_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3140_left 0 0 3 7 (162587743698586) true = box27686_30_gram3141_right := by decide +kernel

theorem box27686_30_gram3142_run : box27686_30_gram3141_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram3141_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram3141_left

def box27686_30_gram3142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3141_left 0 0 1 10 (74785813889194) false).map Grid.toRows)
def box27686_30_gram3142_left : Option (Grid 12) := box27686_30_gram3142_leftRows.map Grid.ofRows
theorem box27686_30_gram3142_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3141_left 0 0 1 10 (74785813889194) false = box27686_30_gram3142_left := by decide +kernel

def box27686_30_gram3142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3141_left 0 0 1 10 (74785813889194) true).map Grid.toRows)
def box27686_30_gram3142_right : Option (Grid 12) := box27686_30_gram3142_rightRows.map Grid.ofRows
theorem box27686_30_gram3142_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3141_left 0 0 1 10 (74785813889194) true = box27686_30_gram3142_right := by decide +kernel

theorem box27686_30_gram3154_run : box27686_30_gram3142_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram3142_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram3142_right

def box27686_30_gram3154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3142_right 0 0 1 7 (-72906672768509) false).map Grid.toRows)
def box27686_30_gram3154_left : Option (Grid 12) := box27686_30_gram3154_leftRows.map Grid.ofRows
theorem box27686_30_gram3154_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3142_right 0 0 1 7 (-72906672768509) false = box27686_30_gram3154_left := by decide +kernel

def box27686_30_gram3154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3142_right 0 0 1 7 (-72906672768509) true).map Grid.toRows)
def box27686_30_gram3154_right : Option (Grid 12) := box27686_30_gram3154_rightRows.map Grid.ofRows
theorem box27686_30_gram3154_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3142_right 0 0 1 7 (-72906672768509) true = box27686_30_gram3154_right := by decide +kernel

theorem box27686_30_gram3156_run : box27686_30_gram3154_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram3154_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram3154_right

def box27686_30_gram3156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3154_right 0 0 3 7 (139124545699893) false).map Grid.toRows)
def box27686_30_gram3156_left : Option (Grid 12) := box27686_30_gram3156_leftRows.map Grid.ofRows
theorem box27686_30_gram3156_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3154_right 0 0 3 7 (139124545699893) false = box27686_30_gram3156_left := by decide +kernel

def box27686_30_gram3156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3154_right 0 0 3 7 (139124545699893) true).map Grid.toRows)
def box27686_30_gram3156_right : Option (Grid 12) := box27686_30_gram3156_rightRows.map Grid.ofRows
theorem box27686_30_gram3156_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3154_right 0 0 3 7 (139124545699893) true = box27686_30_gram3156_right := by decide +kernel

def box27686_30_gram3157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3156_left.bind (run row27686Orientation.signs 1 0xa273))).map Grid.toRows)
def box27686_30_gram3157_run0 : Option (Grid 12) := box27686_30_gram3157_run0Rows.map Grid.ofRows
theorem box27686_30_gram3157_run0_eq : (box27686_30_gram3156_left.bind (run row27686Orientation.signs 1 0xa273)) = box27686_30_gram3157_run0 := by decide +kernel

theorem box27686_30_gram3157_run : box27686_30_gram3156_left.bind (run row27686Orientation.signs 1 0xa273) = box27686_30_gram3157_run0 :=
  box27686_30_gram3157_run0_eq

def box27686_30_gram3157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3157_run0 0 0 1 10 (97240534856990) false).map Grid.toRows)
def box27686_30_gram3157_left : Option (Grid 12) := box27686_30_gram3157_leftRows.map Grid.ofRows
theorem box27686_30_gram3157_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3157_run0 0 0 1 10 (97240534856990) false = box27686_30_gram3157_left := by decide +kernel

def box27686_30_gram3157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3157_run0 0 0 1 10 (97240534856990) true).map Grid.toRows)
def box27686_30_gram3157_right : Option (Grid 12) := box27686_30_gram3157_rightRows.map Grid.ofRows
theorem box27686_30_gram3157_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3157_run0 0 0 1 10 (97240534856990) true = box27686_30_gram3157_right := by decide +kernel

theorem box27686_30_gram3158_run : box27686_30_gram3157_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram3157_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram3157_left

def box27686_30_gram3158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3157_left 0 0 1 7 (-51391522361056) false).map Grid.toRows)
def box27686_30_gram3158_left : Option (Grid 12) := box27686_30_gram3158_leftRows.map Grid.ofRows
theorem box27686_30_gram3158_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3157_left 0 0 1 7 (-51391522361056) false = box27686_30_gram3158_left := by decide +kernel

def box27686_30_gram3158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3157_left 0 0 1 7 (-51391522361056) true).map Grid.toRows)
def box27686_30_gram3158_right : Option (Grid 12) := box27686_30_gram3158_rightRows.map Grid.ofRows
theorem box27686_30_gram3158_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3157_left 0 0 1 7 (-51391522361056) true = box27686_30_gram3158_right := by decide +kernel

def box27686_30_gram3160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3158_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_30_gram3160_run0 : Option (Grid 12) := box27686_30_gram3160_run0Rows.map Grid.ofRows
theorem box27686_30_gram3160_run0_eq : (box27686_30_gram3158_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_30_gram3160_run0 := by decide +kernel

theorem box27686_30_gram3160_run : box27686_30_gram3158_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_30_gram3160_run0 :=
  box27686_30_gram3160_run0_eq

def box27686_30_gram3160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3160_run0 0 0 3 7 (127392946700546) false).map Grid.toRows)
def box27686_30_gram3160_left : Option (Grid 12) := box27686_30_gram3160_leftRows.map Grid.ofRows
theorem box27686_30_gram3160_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3160_run0 0 0 3 7 (127392946700546) false = box27686_30_gram3160_left := by decide +kernel

def box27686_30_gram3160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3160_run0 0 0 3 7 (127392946700546) true).map Grid.toRows)
def box27686_30_gram3160_right : Option (Grid 12) := box27686_30_gram3160_rightRows.map Grid.ofRows
theorem box27686_30_gram3160_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3160_run0 0 0 3 7 (127392946700546) true = box27686_30_gram3160_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
