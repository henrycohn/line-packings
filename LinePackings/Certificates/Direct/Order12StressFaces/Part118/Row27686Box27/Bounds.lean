module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_27_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (208775267882106, 208959985835573)))).map Grid.toRows)
def box27686_27_start : Option (Grid 12) := box27686_27_startRows.map Grid.ofRows
theorem box27686_27_start_eq : (some (angleStart row27686Pattern row27686Cuts (208775267882106, 208959985835573))) = box27686_27_start := by decide +kernel

def box27686_27_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_start.bind (run row27686Orientation.signs 3 0xb76243909140))).map Grid.toRows)
def box27686_27_gram0_run0 : Option (Grid 12) := box27686_27_gram0_run0Rows.map Grid.ofRows
theorem box27686_27_gram0_run0_eq : (box27686_27_start.bind (run row27686Orientation.signs 3 0xb76243909140)) = box27686_27_gram0_run0 := by decide +kernel

theorem box27686_27_gram0_run : box27686_27_start.bind (run row27686Orientation.signs 3 0xb76243909140) = box27686_27_gram0_run0 :=
  box27686_27_gram0_run0_eq

def box27686_27_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram0_run0 0 0 3 7 (20530832313836) false).map Grid.toRows)
def box27686_27_gram0_left : Option (Grid 12) := box27686_27_gram0_leftRows.map Grid.ofRows
theorem box27686_27_gram0_left_eq : splitChild? row27686Orientation.signs box27686_27_gram0_run0 0 0 3 7 (20530832313836) false = box27686_27_gram0_left := by decide +kernel

def box27686_27_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram0_run0 0 0 3 7 (20530832313836) true).map Grid.toRows)
def box27686_27_gram0_right : Option (Grid 12) := box27686_27_gram0_rightRows.map Grid.ofRows
theorem box27686_27_gram0_right_eq : splitChild? row27686Orientation.signs box27686_27_gram0_run0 0 0 3 7 (20530832313836) true = box27686_27_gram0_right := by decide +kernel

theorem box27686_27_gram1_run : box27686_27_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram0_left

def box27686_27_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram0_left 0 0 3 7 (-73683744447032) false).map Grid.toRows)
def box27686_27_gram1_left : Option (Grid 12) := box27686_27_gram1_leftRows.map Grid.ofRows
theorem box27686_27_gram1_left_eq : splitChild? row27686Orientation.signs box27686_27_gram0_left 0 0 3 7 (-73683744447032) false = box27686_27_gram1_left := by decide +kernel

def box27686_27_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram0_left 0 0 3 7 (-73683744447032) true).map Grid.toRows)
def box27686_27_gram1_right : Option (Grid 12) := box27686_27_gram1_rightRows.map Grid.ofRows
theorem box27686_27_gram1_right_eq : splitChild? row27686Orientation.signs box27686_27_gram0_left 0 0 3 7 (-73683744447032) true = box27686_27_gram1_right := by decide +kernel

theorem box27686_27_gram31_run : box27686_27_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1_right

def box27686_27_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1_right 0 0 1 7 (-118595035286889) false).map Grid.toRows)
def box27686_27_gram31_left : Option (Grid 12) := box27686_27_gram31_leftRows.map Grid.ofRows
theorem box27686_27_gram31_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1_right 0 0 1 7 (-118595035286889) false = box27686_27_gram31_left := by decide +kernel

def box27686_27_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1_right 0 0 1 7 (-118595035286889) true).map Grid.toRows)
def box27686_27_gram31_right : Option (Grid 12) := box27686_27_gram31_rightRows.map Grid.ofRows
theorem box27686_27_gram31_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1_right 0 0 1 7 (-118595035286889) true = box27686_27_gram31_right := by decide +kernel

theorem box27686_27_gram32_run : box27686_27_gram31_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram31_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram31_left

def box27686_27_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram31_left 0 0 1 10 (118595035286888) false).map Grid.toRows)
def box27686_27_gram32_left : Option (Grid 12) := box27686_27_gram32_leftRows.map Grid.ofRows
theorem box27686_27_gram32_left_eq : splitChild? row27686Orientation.signs box27686_27_gram31_left 0 0 1 10 (118595035286888) false = box27686_27_gram32_left := by decide +kernel

def box27686_27_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram31_left 0 0 1 10 (118595035286888) true).map Grid.toRows)
def box27686_27_gram32_right : Option (Grid 12) := box27686_27_gram32_rightRows.map Grid.ofRows
theorem box27686_27_gram32_right_eq : splitChild? row27686Orientation.signs box27686_27_gram31_left 0 0 1 10 (118595035286888) true = box27686_27_gram32_right := by decide +kernel

theorem box27686_27_gram33_run : box27686_27_gram32_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram32_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram32_left

def box27686_27_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram32_left 0 0 3 7 (-26576456066598) false).map Grid.toRows)
def box27686_27_gram33_left : Option (Grid 12) := box27686_27_gram33_leftRows.map Grid.ofRows
theorem box27686_27_gram33_left_eq : splitChild? row27686Orientation.signs box27686_27_gram32_left 0 0 3 7 (-26576456066598) false = box27686_27_gram33_left := by decide +kernel

def box27686_27_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram32_left 0 0 3 7 (-26576456066598) true).map Grid.toRows)
def box27686_27_gram33_right : Option (Grid 12) := box27686_27_gram33_rightRows.map Grid.ofRows
theorem box27686_27_gram33_right_eq : splitChild? row27686Orientation.signs box27686_27_gram32_left 0 0 3 7 (-26576456066598) true = box27686_27_gram33_right := by decide +kernel

theorem box27686_27_gram118_run : box27686_27_gram32_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram32_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram32_right

def box27686_27_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram32_right 0 0 3 7 (-26576456066598) false).map Grid.toRows)
def box27686_27_gram118_left : Option (Grid 12) := box27686_27_gram118_leftRows.map Grid.ofRows
theorem box27686_27_gram118_left_eq : splitChild? row27686Orientation.signs box27686_27_gram32_right 0 0 3 7 (-26576456066598) false = box27686_27_gram118_left := by decide +kernel

def box27686_27_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram32_right 0 0 3 7 (-26576456066598) true).map Grid.toRows)
def box27686_27_gram118_right : Option (Grid 12) := box27686_27_gram118_rightRows.map Grid.ofRows
theorem box27686_27_gram118_right_eq : splitChild? row27686Orientation.signs box27686_27_gram32_right 0 0 3 7 (-26576456066598) true = box27686_27_gram118_right := by decide +kernel

def box27686_27_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram118_right.bind (run row27686Orientation.signs 4 0x7130703171307031))).map Grid.toRows)
def box27686_27_gram166_run0 : Option (Grid 12) := box27686_27_gram166_run0Rows.map Grid.ofRows
theorem box27686_27_gram166_run0_eq : (box27686_27_gram118_right.bind (run row27686Orientation.signs 4 0x7130703171307031)) = box27686_27_gram166_run0 := by decide +kernel

theorem box27686_27_gram166_run : box27686_27_gram118_right.bind (run row27686Orientation.signs 4 0x7130703171307031) = box27686_27_gram166_run0 :=
  box27686_27_gram166_run0_eq

def box27686_27_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram166_run0 0 0 1 10 (163777510561230) false).map Grid.toRows)
def box27686_27_gram166_left : Option (Grid 12) := box27686_27_gram166_leftRows.map Grid.ofRows
theorem box27686_27_gram166_left_eq : splitChild? row27686Orientation.signs box27686_27_gram166_run0 0 0 1 10 (163777510561230) false = box27686_27_gram166_left := by decide +kernel

def box27686_27_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram166_run0 0 0 1 10 (163777510561230) true).map Grid.toRows)
def box27686_27_gram166_right : Option (Grid 12) := box27686_27_gram166_rightRows.map Grid.ofRows
theorem box27686_27_gram166_right_eq : splitChild? row27686Orientation.signs box27686_27_gram166_run0 0 0 1 10 (163777510561230) true = box27686_27_gram166_right := by decide +kernel

theorem box27686_27_gram167_run : box27686_27_gram166_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram166_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram166_left

def box27686_27_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram166_left 0 0 1 7 (-160479349897997) false).map Grid.toRows)
def box27686_27_gram167_left : Option (Grid 12) := box27686_27_gram167_leftRows.map Grid.ofRows
theorem box27686_27_gram167_left_eq : splitChild? row27686Orientation.signs box27686_27_gram166_left 0 0 1 7 (-160479349897997) false = box27686_27_gram167_left := by decide +kernel

def box27686_27_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram166_left 0 0 1 7 (-160479349897997) true).map Grid.toRows)
def box27686_27_gram167_right : Option (Grid 12) := box27686_27_gram167_rightRows.map Grid.ofRows
theorem box27686_27_gram167_right_eq : splitChild? row27686Orientation.signs box27686_27_gram166_left 0 0 1 7 (-160479349897997) true = box27686_27_gram167_right := by decide +kernel

def box27686_27_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram167_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_27_gram169_run0 : Option (Grid 12) := box27686_27_gram169_run0Rows.map Grid.ofRows
theorem box27686_27_gram169_run0_eq : (box27686_27_gram167_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_27_gram169_run0 := by decide +kernel

theorem box27686_27_gram169_run : box27686_27_gram167_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_27_gram169_run0 :=
  box27686_27_gram169_run0_eq

def box27686_27_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram169_run0 0 0 3 7 (-3022811876381) false).map Grid.toRows)
def box27686_27_gram169_left : Option (Grid 12) := box27686_27_gram169_leftRows.map Grid.ofRows
theorem box27686_27_gram169_left_eq : splitChild? row27686Orientation.signs box27686_27_gram169_run0 0 0 3 7 (-3022811876381) false = box27686_27_gram169_left := by decide +kernel

def box27686_27_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram169_run0 0 0 3 7 (-3022811876381) true).map Grid.toRows)
def box27686_27_gram169_right : Option (Grid 12) := box27686_27_gram169_rightRows.map Grid.ofRows
theorem box27686_27_gram169_right_eq : splitChild? row27686Orientation.signs box27686_27_gram169_run0 0 0 3 7 (-3022811876381) true = box27686_27_gram169_right := by decide +kernel

theorem box27686_27_gram170_run : box27686_27_gram169_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram169_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram169_left

def box27686_27_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram169_left 0 0 1 10 (141186272924059) false).map Grid.toRows)
def box27686_27_gram170_left : Option (Grid 12) := box27686_27_gram170_leftRows.map Grid.ofRows
theorem box27686_27_gram170_left_eq : splitChild? row27686Orientation.signs box27686_27_gram169_left 0 0 1 10 (141186272924059) false = box27686_27_gram170_left := by decide +kernel

def box27686_27_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram169_left 0 0 1 10 (141186272924059) true).map Grid.toRows)
def box27686_27_gram170_right : Option (Grid 12) := box27686_27_gram170_rightRows.map Grid.ofRows
theorem box27686_27_gram170_right_eq : splitChild? row27686Orientation.signs box27686_27_gram169_left 0 0 1 10 (141186272924059) true = box27686_27_gram170_right := by decide +kernel

def box27686_27_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram169_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
def box27686_27_gram227_run0 : Option (Grid 12) := box27686_27_gram227_run0Rows.map Grid.ofRows
theorem box27686_27_gram227_run0_eq : (box27686_27_gram169_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_27_gram227_run0 := by decide +kernel

theorem box27686_27_gram227_run : box27686_27_gram169_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_27_gram227_run0 :=
  box27686_27_gram227_run0_eq

def box27686_27_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram227_run0 0 0 1 10 (141186272924059) false).map Grid.toRows)
def box27686_27_gram227_left : Option (Grid 12) := box27686_27_gram227_leftRows.map Grid.ofRows
theorem box27686_27_gram227_left_eq : splitChild? row27686Orientation.signs box27686_27_gram227_run0 0 0 1 10 (141186272924059) false = box27686_27_gram227_left := by decide +kernel

def box27686_27_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram227_run0 0 0 1 10 (141186272924059) true).map Grid.toRows)
def box27686_27_gram227_right : Option (Grid 12) := box27686_27_gram227_rightRows.map Grid.ofRows
theorem box27686_27_gram227_right_eq : splitChild? row27686Orientation.signs box27686_27_gram227_run0 0 0 1 10 (141186272924059) true = box27686_27_gram227_right := by decide +kernel

theorem box27686_27_gram303_run : box27686_27_gram31_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram31_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram31_right

def box27686_27_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram31_right 0 0 1 10 (118595035286888) false).map Grid.toRows)
def box27686_27_gram303_left : Option (Grid 12) := box27686_27_gram303_leftRows.map Grid.ofRows
theorem box27686_27_gram303_left_eq : splitChild? row27686Orientation.signs box27686_27_gram31_right 0 0 1 10 (118595035286888) false = box27686_27_gram303_left := by decide +kernel

def box27686_27_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram31_right 0 0 1 10 (118595035286888) true).map Grid.toRows)
def box27686_27_gram303_right : Option (Grid 12) := box27686_27_gram303_rightRows.map Grid.ofRows
theorem box27686_27_gram303_right_eq : splitChild? row27686Orientation.signs box27686_27_gram31_right 0 0 1 10 (118595035286888) true = box27686_27_gram303_right := by decide +kernel

theorem box27686_27_gram304_run : box27686_27_gram303_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram303_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram303_left

def box27686_27_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram303_left 0 0 3 7 (-26576456066598) false).map Grid.toRows)
def box27686_27_gram304_left : Option (Grid 12) := box27686_27_gram304_leftRows.map Grid.ofRows
theorem box27686_27_gram304_left_eq : splitChild? row27686Orientation.signs box27686_27_gram303_left 0 0 3 7 (-26576456066598) false = box27686_27_gram304_left := by decide +kernel

def box27686_27_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram303_left 0 0 3 7 (-26576456066598) true).map Grid.toRows)
def box27686_27_gram304_right : Option (Grid 12) := box27686_27_gram304_rightRows.map Grid.ofRows
theorem box27686_27_gram304_right_eq : splitChild? row27686Orientation.signs box27686_27_gram303_left 0 0 3 7 (-26576456066598) true = box27686_27_gram304_right := by decide +kernel

def box27686_27_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram304_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
def box27686_27_gram305_run0 : Option (Grid 12) := box27686_27_gram305_run0Rows.map Grid.ofRows
theorem box27686_27_gram305_run0_eq : (box27686_27_gram304_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_27_gram305_run0 := by decide +kernel

theorem box27686_27_gram305_run : box27686_27_gram304_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_27_gram305_run0 :=
  box27686_27_gram305_run0_eq

def box27686_27_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram305_run0 0 0 1 7 (-73412560012547) false).map Grid.toRows)
def box27686_27_gram305_left : Option (Grid 12) := box27686_27_gram305_leftRows.map Grid.ofRows
theorem box27686_27_gram305_left_eq : splitChild? row27686Orientation.signs box27686_27_gram305_run0 0 0 1 7 (-73412560012547) false = box27686_27_gram305_left := by decide +kernel

def box27686_27_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram305_run0 0 0 1 7 (-73412560012547) true).map Grid.toRows)
def box27686_27_gram305_right : Option (Grid 12) := box27686_27_gram305_rightRows.map Grid.ofRows
theorem box27686_27_gram305_right_eq : splitChild? row27686Orientation.signs box27686_27_gram305_run0 0 0 1 7 (-73412560012547) true = box27686_27_gram305_right := by decide +kernel

def box27686_27_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram305_right.bind (run row27686Orientation.signs 5 0x21307032327087317031))).map Grid.toRows)
def box27686_27_gram345_run0 : Option (Grid 12) := box27686_27_gram345_run0Rows.map Grid.ofRows
theorem box27686_27_gram345_run0_eq : (box27686_27_gram305_right.bind (run row27686Orientation.signs 5 0x21307032327087317031)) = box27686_27_gram345_run0 := by decide +kernel

theorem box27686_27_gram345_run : box27686_27_gram305_right.bind (run row27686Orientation.signs 5 0x21307032327087317031) = box27686_27_gram345_run0 :=
  box27686_27_gram345_run0_eq

def box27686_27_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram345_run0 0 0 1 10 (73412560012546) false).map Grid.toRows)
def box27686_27_gram345_left : Option (Grid 12) := box27686_27_gram345_leftRows.map Grid.ofRows
theorem box27686_27_gram345_left_eq : splitChild? row27686Orientation.signs box27686_27_gram345_run0 0 0 1 10 (73412560012546) false = box27686_27_gram345_left := by decide +kernel

def box27686_27_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram345_run0 0 0 1 10 (73412560012546) true).map Grid.toRows)
def box27686_27_gram345_right : Option (Grid 12) := box27686_27_gram345_rightRows.map Grid.ofRows
theorem box27686_27_gram345_right_eq : splitChild? row27686Orientation.signs box27686_27_gram345_run0 0 0 1 10 (73412560012546) true = box27686_27_gram345_right := by decide +kernel

theorem box27686_27_gram364_run : box27686_27_gram304_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram304_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram304_right

def box27686_27_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram304_right 0 0 1 7 (-73412560012547) false).map Grid.toRows)
def box27686_27_gram364_left : Option (Grid 12) := box27686_27_gram364_leftRows.map Grid.ofRows
theorem box27686_27_gram364_left_eq : splitChild? row27686Orientation.signs box27686_27_gram304_right 0 0 1 7 (-73412560012547) false = box27686_27_gram364_left := by decide +kernel

def box27686_27_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram304_right 0 0 1 7 (-73412560012547) true).map Grid.toRows)
def box27686_27_gram364_right : Option (Grid 12) := box27686_27_gram364_rightRows.map Grid.ofRows
theorem box27686_27_gram364_right_eq : splitChild? row27686Orientation.signs box27686_27_gram304_right 0 0 1 7 (-73412560012547) true = box27686_27_gram364_right := by decide +kernel

theorem box27686_27_gram365_run : box27686_27_gram364_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram364_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram364_left

def box27686_27_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram364_left 0 0 1 10 (73412560012546) false).map Grid.toRows)
def box27686_27_gram365_left : Option (Grid 12) := box27686_27_gram365_leftRows.map Grid.ofRows
theorem box27686_27_gram365_left_eq : splitChild? row27686Orientation.signs box27686_27_gram364_left 0 0 1 10 (73412560012546) false = box27686_27_gram365_left := by decide +kernel

def box27686_27_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram364_left 0 0 1 10 (73412560012546) true).map Grid.toRows)
def box27686_27_gram365_right : Option (Grid 12) := box27686_27_gram365_rightRows.map Grid.ofRows
theorem box27686_27_gram365_right_eq : splitChild? row27686Orientation.signs box27686_27_gram364_left 0 0 1 10 (73412560012546) true = box27686_27_gram365_right := by decide +kernel

theorem box27686_27_gram385_run : box27686_27_gram365_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram365_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram365_right

def box27686_27_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram365_right 0 0 3 7 (-3022811876381) false).map Grid.toRows)
def box27686_27_gram385_left : Option (Grid 12) := box27686_27_gram385_leftRows.map Grid.ofRows
theorem box27686_27_gram385_left_eq : splitChild? row27686Orientation.signs box27686_27_gram365_right 0 0 3 7 (-3022811876381) false = box27686_27_gram385_left := by decide +kernel

def box27686_27_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram365_right 0 0 3 7 (-3022811876381) true).map Grid.toRows)
def box27686_27_gram385_right : Option (Grid 12) := box27686_27_gram385_rightRows.map Grid.ofRows
theorem box27686_27_gram385_right_eq : splitChild? row27686Orientation.signs box27686_27_gram365_right 0 0 3 7 (-3022811876381) true = box27686_27_gram385_right := by decide +kernel

theorem box27686_27_gram386_run : box27686_27_gram385_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram385_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram385_left

def box27686_27_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram385_left 0 0 1 7 (-96003797649718) false).map Grid.toRows)
def box27686_27_gram386_left : Option (Grid 12) := box27686_27_gram386_leftRows.map Grid.ofRows
theorem box27686_27_gram386_left_eq : splitChild? row27686Orientation.signs box27686_27_gram385_left 0 0 1 7 (-96003797649718) false = box27686_27_gram386_left := by decide +kernel

def box27686_27_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram385_left 0 0 1 7 (-96003797649718) true).map Grid.toRows)
def box27686_27_gram386_right : Option (Grid 12) := box27686_27_gram386_rightRows.map Grid.ofRows
theorem box27686_27_gram386_right_eq : splitChild? row27686Orientation.signs box27686_27_gram385_left 0 0 1 7 (-96003797649718) true = box27686_27_gram386_right := by decide +kernel

def box27686_27_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram386_right.bind (run row27686Orientation.signs 5 0x9230327087a3a3717031))).map Grid.toRows)
def box27686_27_gram396_run0 : Option (Grid 12) := box27686_27_gram396_run0Rows.map Grid.ofRows
theorem box27686_27_gram396_run0_eq : (box27686_27_gram386_right.bind (run row27686Orientation.signs 5 0x9230327087a3a3717031)) = box27686_27_gram396_run0 := by decide +kernel

theorem box27686_27_gram396_run : box27686_27_gram386_right.bind (run row27686Orientation.signs 5 0x9230327087a3a3717031) = box27686_27_gram396_run0 :=
  box27686_27_gram396_run0_eq

def box27686_27_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram396_run0 0 0 1 10 (96003797649717) false).map Grid.toRows)
def box27686_27_gram396_left : Option (Grid 12) := box27686_27_gram396_leftRows.map Grid.ofRows
theorem box27686_27_gram396_left_eq : splitChild? row27686Orientation.signs box27686_27_gram396_run0 0 0 1 10 (96003797649717) false = box27686_27_gram396_left := by decide +kernel

def box27686_27_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram396_run0 0 0 1 10 (96003797649717) true).map Grid.toRows)
def box27686_27_gram396_right : Option (Grid 12) := box27686_27_gram396_rightRows.map Grid.ofRows
theorem box27686_27_gram396_right_eq : splitChild? row27686Orientation.signs box27686_27_gram396_run0 0 0 1 10 (96003797649717) true = box27686_27_gram396_right := by decide +kernel

def box27686_27_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram364_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_27_gram444_run0 : Option (Grid 12) := box27686_27_gram444_run0Rows.map Grid.ofRows
theorem box27686_27_gram444_run0_eq : (box27686_27_gram364_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_27_gram444_run0 := by decide +kernel

theorem box27686_27_gram444_run : box27686_27_gram364_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_27_gram444_run0 :=
  box27686_27_gram444_run0_eq

def box27686_27_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram444_run0 0 0 1 10 (73412560012546) false).map Grid.toRows)
def box27686_27_gram444_left : Option (Grid 12) := box27686_27_gram444_leftRows.map Grid.ofRows
theorem box27686_27_gram444_left_eq : splitChild? row27686Orientation.signs box27686_27_gram444_run0 0 0 1 10 (73412560012546) false = box27686_27_gram444_left := by decide +kernel

def box27686_27_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram444_run0 0 0 1 10 (73412560012546) true).map Grid.toRows)
def box27686_27_gram444_right : Option (Grid 12) := box27686_27_gram444_rightRows.map Grid.ofRows
theorem box27686_27_gram444_right_eq : splitChild? row27686Orientation.signs box27686_27_gram444_run0 0 0 1 10 (73412560012546) true = box27686_27_gram444_right := by decide +kernel

theorem box27686_27_gram445_run : box27686_27_gram444_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram444_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram444_left

def box27686_27_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram444_left 0 0 3 7 (-3022811876381) false).map Grid.toRows)
def box27686_27_gram445_left : Option (Grid 12) := box27686_27_gram445_leftRows.map Grid.ofRows
theorem box27686_27_gram445_left_eq : splitChild? row27686Orientation.signs box27686_27_gram444_left 0 0 3 7 (-3022811876381) false = box27686_27_gram445_left := by decide +kernel

def box27686_27_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram444_left 0 0 3 7 (-3022811876381) true).map Grid.toRows)
def box27686_27_gram445_right : Option (Grid 12) := box27686_27_gram445_rightRows.map Grid.ofRows
theorem box27686_27_gram445_right_eq : splitChild? row27686Orientation.signs box27686_27_gram444_left 0 0 3 7 (-3022811876381) true = box27686_27_gram445_right := by decide +kernel

theorem box27686_27_gram474_run : box27686_27_gram444_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram444_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram444_right

def box27686_27_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram444_right 0 0 3 7 (-3022811876381) false).map Grid.toRows)
def box27686_27_gram474_left : Option (Grid 12) := box27686_27_gram474_leftRows.map Grid.ofRows
theorem box27686_27_gram474_left_eq : splitChild? row27686Orientation.signs box27686_27_gram444_right 0 0 3 7 (-3022811876381) false = box27686_27_gram474_left := by decide +kernel

def box27686_27_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram444_right 0 0 3 7 (-3022811876381) true).map Grid.toRows)
def box27686_27_gram474_right : Option (Grid 12) := box27686_27_gram474_rightRows.map Grid.ofRows
theorem box27686_27_gram474_right_eq : splitChild? row27686Orientation.signs box27686_27_gram444_right 0 0 3 7 (-3022811876381) true = box27686_27_gram474_right := by decide +kernel

def box27686_27_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram474_left.bind (run row27686Orientation.signs 18 0x2173321087a32173213032102173213032102173213032102173321021732130a3713270))).map Grid.toRows)
def box27686_27_gram475_run0 : Option (Grid 12) := box27686_27_gram475_run0Rows.map Grid.ofRows
theorem box27686_27_gram475_run0_eq : (box27686_27_gram474_left.bind (run row27686Orientation.signs 18 0x2173321087a32173213032102173213032102173213032102173321021732130a3713270)) = box27686_27_gram475_run0 := by decide +kernel

theorem box27686_27_gram475_run : box27686_27_gram474_left.bind (run row27686Orientation.signs 18 0x2173321087a32173213032102173213032102173213032102173321021732130a3713270) = box27686_27_gram475_run0 :=
  box27686_27_gram475_run0_eq

def box27686_27_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram475_run0 0 0 1 10 (96003797649717) false).map Grid.toRows)
def box27686_27_gram475_left : Option (Grid 12) := box27686_27_gram475_leftRows.map Grid.ofRows
theorem box27686_27_gram475_left_eq : splitChild? row27686Orientation.signs box27686_27_gram475_run0 0 0 1 10 (96003797649717) false = box27686_27_gram475_left := by decide +kernel

def box27686_27_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram475_run0 0 0 1 10 (96003797649717) true).map Grid.toRows)
def box27686_27_gram475_right : Option (Grid 12) := box27686_27_gram475_rightRows.map Grid.ofRows
theorem box27686_27_gram475_right_eq : splitChild? row27686Orientation.signs box27686_27_gram475_run0 0 0 1 10 (96003797649717) true = box27686_27_gram475_right := by decide +kernel

def box27686_27_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram474_right.bind (run row27686Orientation.signs 1 0x3270))).map Grid.toRows)
def box27686_27_gram500_run0 : Option (Grid 12) := box27686_27_gram500_run0Rows.map Grid.ofRows
theorem box27686_27_gram500_run0_eq : (box27686_27_gram474_right.bind (run row27686Orientation.signs 1 0x3270)) = box27686_27_gram500_run0 := by decide +kernel

theorem box27686_27_gram500_run : box27686_27_gram474_right.bind (run row27686Orientation.signs 1 0x3270) = box27686_27_gram500_run0 :=
  box27686_27_gram500_run0_eq

def box27686_27_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram500_run0 0 0 1 7 (-50821322375376) false).map Grid.toRows)
def box27686_27_gram500_left : Option (Grid 12) := box27686_27_gram500_leftRows.map Grid.ofRows
theorem box27686_27_gram500_left_eq : splitChild? row27686Orientation.signs box27686_27_gram500_run0 0 0 1 7 (-50821322375376) false = box27686_27_gram500_left := by decide +kernel

def box27686_27_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram500_run0 0 0 1 7 (-50821322375376) true).map Grid.toRows)
def box27686_27_gram500_right : Option (Grid 12) := box27686_27_gram500_rightRows.map Grid.ofRows
theorem box27686_27_gram500_right_eq : splitChild? row27686Orientation.signs box27686_27_gram500_run0 0 0 1 7 (-50821322375376) true = box27686_27_gram500_right := by decide +kernel

def box27686_27_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram500_left.bind (run row27686Orientation.signs 3 0x87a3a3719230))).map Grid.toRows)
def box27686_27_gram501_run0 : Option (Grid 12) := box27686_27_gram501_run0Rows.map Grid.ofRows
theorem box27686_27_gram501_run0_eq : (box27686_27_gram500_left.bind (run row27686Orientation.signs 3 0x87a3a3719230)) = box27686_27_gram501_run0 := by decide +kernel

theorem box27686_27_gram501_run : box27686_27_gram500_left.bind (run row27686Orientation.signs 3 0x87a3a3719230) = box27686_27_gram501_run0 :=
  box27686_27_gram501_run0_eq

def box27686_27_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram501_run0 0 0 1 10 (96003797649717) false).map Grid.toRows)
def box27686_27_gram501_left : Option (Grid 12) := box27686_27_gram501_leftRows.map Grid.ofRows
theorem box27686_27_gram501_left_eq : splitChild? row27686Orientation.signs box27686_27_gram501_run0 0 0 1 10 (96003797649717) false = box27686_27_gram501_left := by decide +kernel

def box27686_27_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram501_run0 0 0 1 10 (96003797649717) true).map Grid.toRows)
def box27686_27_gram501_right : Option (Grid 12) := box27686_27_gram501_rightRows.map Grid.ofRows
theorem box27686_27_gram501_right_eq : splitChild? row27686Orientation.signs box27686_27_gram501_run0 0 0 1 10 (96003797649717) true = box27686_27_gram501_right := by decide +kernel

theorem box27686_27_gram537_run : box27686_27_gram303_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram303_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram303_right

def box27686_27_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram303_right 0 0 3 7 (-26576456066598) false).map Grid.toRows)
def box27686_27_gram537_left : Option (Grid 12) := box27686_27_gram537_leftRows.map Grid.ofRows
theorem box27686_27_gram537_left_eq : splitChild? row27686Orientation.signs box27686_27_gram303_right 0 0 3 7 (-26576456066598) false = box27686_27_gram537_left := by decide +kernel

def box27686_27_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram303_right 0 0 3 7 (-26576456066598) true).map Grid.toRows)
def box27686_27_gram537_right : Option (Grid 12) := box27686_27_gram537_rightRows.map Grid.ofRows
theorem box27686_27_gram537_right_eq : splitChild? row27686Orientation.signs box27686_27_gram303_right 0 0 3 7 (-26576456066598) true = box27686_27_gram537_right := by decide +kernel

def box27686_27_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram537_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
def box27686_27_gram538_run0 : Option (Grid 12) := box27686_27_gram538_run0Rows.map Grid.ofRows
theorem box27686_27_gram538_run0_eq : (box27686_27_gram537_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_27_gram538_run0 := by decide +kernel

theorem box27686_27_gram538_run : box27686_27_gram537_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_27_gram538_run0 :=
  box27686_27_gram538_run0_eq

def box27686_27_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram538_run0 0 0 1 10 (158840076073020) false).map Grid.toRows)
def box27686_27_gram538_left : Option (Grid 12) := box27686_27_gram538_leftRows.map Grid.ofRows
theorem box27686_27_gram538_left_eq : splitChild? row27686Orientation.signs box27686_27_gram538_run0 0 0 1 10 (158840076073020) false = box27686_27_gram538_left := by decide +kernel

def box27686_27_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram538_run0 0 0 1 10 (158840076073020) true).map Grid.toRows)
def box27686_27_gram538_right : Option (Grid 12) := box27686_27_gram538_rightRows.map Grid.ofRows
theorem box27686_27_gram538_right_eq : splitChild? row27686Orientation.signs box27686_27_gram538_run0 0 0 1 10 (158840076073020) true = box27686_27_gram538_right := by decide +kernel

theorem box27686_27_gram539_run : box27686_27_gram538_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram538_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram538_left

def box27686_27_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram538_left 0 0 1 7 (-81088344441533) false).map Grid.toRows)
def box27686_27_gram539_left : Option (Grid 12) := box27686_27_gram539_leftRows.map Grid.ofRows
theorem box27686_27_gram539_left_eq : splitChild? row27686Orientation.signs box27686_27_gram538_left 0 0 1 7 (-81088344441533) false = box27686_27_gram539_left := by decide +kernel

def box27686_27_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram538_left 0 0 1 7 (-81088344441533) true).map Grid.toRows)
def box27686_27_gram539_right : Option (Grid 12) := box27686_27_gram539_rightRows.map Grid.ofRows
theorem box27686_27_gram539_right_eq : splitChild? row27686Orientation.signs box27686_27_gram538_left 0 0 1 7 (-81088344441533) true = box27686_27_gram539_right := by decide +kernel

def box27686_27_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram539_left.bind (run row27686Orientation.signs 5 0x9541437575a154a1a471))).map Grid.toRows)
def box27686_27_gram540_run0 : Option (Grid 12) := box27686_27_gram540_run0Rows.map Grid.ofRows
theorem box27686_27_gram540_run0_eq : (box27686_27_gram539_left.bind (run row27686Orientation.signs 5 0x9541437575a154a1a471)) = box27686_27_gram540_run0 := by decide +kernel

theorem box27686_27_gram540_run : box27686_27_gram539_left.bind (run row27686Orientation.signs 5 0x9541437575a154a1a471) = box27686_27_gram540_run0 :=
  box27686_27_gram540_run0_eq

def box27686_27_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram540_run0 0 0 1 10 (138717555679954) false).map Grid.toRows)
def box27686_27_gram540_left : Option (Grid 12) := box27686_27_gram540_leftRows.map Grid.ofRows
theorem box27686_27_gram540_left_eq : splitChild? row27686Orientation.signs box27686_27_gram540_run0 0 0 1 10 (138717555679954) false = box27686_27_gram540_left := by decide +kernel

def box27686_27_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram540_run0 0 0 1 10 (138717555679954) true).map Grid.toRows)
def box27686_27_gram540_right : Option (Grid 12) := box27686_27_gram540_rightRows.map Grid.ofRows
theorem box27686_27_gram540_right_eq : splitChild? row27686Orientation.signs box27686_27_gram540_run0 0 0 1 10 (138717555679954) true = box27686_27_gram540_right := by decide +kernel

theorem box27686_27_gram591_run : box27686_27_gram537_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram537_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram537_right

def box27686_27_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram537_right 0 0 1 7 (-73412560012547) false).map Grid.toRows)
def box27686_27_gram591_left : Option (Grid 12) := box27686_27_gram591_leftRows.map Grid.ofRows
theorem box27686_27_gram591_left_eq : splitChild? row27686Orientation.signs box27686_27_gram537_right 0 0 1 7 (-73412560012547) false = box27686_27_gram591_left := by decide +kernel

def box27686_27_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram537_right 0 0 1 7 (-73412560012547) true).map Grid.toRows)
def box27686_27_gram591_right : Option (Grid 12) := box27686_27_gram591_rightRows.map Grid.ofRows
theorem box27686_27_gram591_right_eq : splitChild? row27686Orientation.signs box27686_27_gram537_right 0 0 1 7 (-73412560012547) true = box27686_27_gram591_right := by decide +kernel

theorem box27686_27_gram592_run : box27686_27_gram591_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram591_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram591_left

def box27686_27_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram591_left 0 0 1 10 (163036134715707) false).map Grid.toRows)
def box27686_27_gram592_left : Option (Grid 12) := box27686_27_gram592_leftRows.map Grid.ofRows
theorem box27686_27_gram592_left_eq : splitChild? row27686Orientation.signs box27686_27_gram591_left 0 0 1 10 (163036134715707) false = box27686_27_gram592_left := by decide +kernel

def box27686_27_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram591_left 0 0 1 10 (163036134715707) true).map Grid.toRows)
def box27686_27_gram592_right : Option (Grid 12) := box27686_27_gram592_rightRows.map Grid.ofRows
theorem box27686_27_gram592_right_eq : splitChild? row27686Orientation.signs box27686_27_gram591_left 0 0 1 10 (163036134715707) true = box27686_27_gram592_right := by decide +kernel

def box27686_27_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram592_left.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
def box27686_27_gram593_run0 : Option (Grid 12) := box27686_27_gram593_run0Rows.map Grid.ofRows
theorem box27686_27_gram593_run0_eq : (box27686_27_gram592_left.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_27_gram593_run0 := by decide +kernel

theorem box27686_27_gram593_run : box27686_27_gram592_left.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_27_gram593_run0 :=
  box27686_27_gram593_run0_eq

def box27686_27_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram593_run0 0 0 3 7 (-3022811876381) false).map Grid.toRows)
def box27686_27_gram593_left : Option (Grid 12) := box27686_27_gram593_leftRows.map Grid.ofRows
theorem box27686_27_gram593_left_eq : splitChild? row27686Orientation.signs box27686_27_gram593_run0 0 0 3 7 (-3022811876381) false = box27686_27_gram593_left := by decide +kernel

def box27686_27_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram593_run0 0 0 3 7 (-3022811876381) true).map Grid.toRows)
def box27686_27_gram593_right : Option (Grid 12) := box27686_27_gram593_rightRows.map Grid.ofRows
theorem box27686_27_gram593_right_eq : splitChild? row27686Orientation.signs box27686_27_gram593_run0 0 0 3 7 (-3022811876381) true = box27686_27_gram593_right := by decide +kernel

def box27686_27_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram593_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
def box27686_27_gram594_run0 : Option (Grid 12) := box27686_27_gram594_run0Rows.map Grid.ofRows
theorem box27686_27_gram594_run0_eq : (box27686_27_gram593_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_27_gram594_run0 := by decide +kernel

theorem box27686_27_gram594_run : box27686_27_gram593_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_27_gram594_run0 :=
  box27686_27_gram594_run0_eq

def box27686_27_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram594_run0 0 0 1 7 (-96003797649718) false).map Grid.toRows)
def box27686_27_gram594_left : Option (Grid 12) := box27686_27_gram594_leftRows.map Grid.ofRows
theorem box27686_27_gram594_left_eq : splitChild? row27686Orientation.signs box27686_27_gram594_run0 0 0 1 7 (-96003797649718) false = box27686_27_gram594_left := by decide +kernel

def box27686_27_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram594_run0 0 0 1 7 (-96003797649718) true).map Grid.toRows)
def box27686_27_gram594_right : Option (Grid 12) := box27686_27_gram594_rightRows.map Grid.ofRows
theorem box27686_27_gram594_right_eq : splitChild? row27686Orientation.signs box27686_27_gram594_run0 0 0 1 7 (-96003797649718) true = box27686_27_gram594_right := by decide +kernel

def box27686_27_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram594_left.bind (run row27686Orientation.signs 8 0x9230a9419541403132709143a4714371))).map Grid.toRows)
def box27686_27_gram595_run0 : Option (Grid 12) := box27686_27_gram595_run0Rows.map Grid.ofRows
theorem box27686_27_gram595_run0_eq : (box27686_27_gram594_left.bind (run row27686Orientation.signs 8 0x9230a9419541403132709143a4714371)) = box27686_27_gram595_run0 := by decide +kernel

theorem box27686_27_gram595_run : box27686_27_gram594_left.bind (run row27686Orientation.signs 8 0x9230a9419541403132709143a4714371) = box27686_27_gram595_run0 :=
  box27686_27_gram595_run0_eq

def box27686_27_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram595_run0 0 0 1 10 (140815585001297) false).map Grid.toRows)
def box27686_27_gram595_left : Option (Grid 12) := box27686_27_gram595_leftRows.map Grid.ofRows
theorem box27686_27_gram595_left_eq : splitChild? row27686Orientation.signs box27686_27_gram595_run0 0 0 1 10 (140815585001297) false = box27686_27_gram595_left := by decide +kernel

def box27686_27_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram595_run0 0 0 1 10 (140815585001297) true).map Grid.toRows)
def box27686_27_gram595_right : Option (Grid 12) := box27686_27_gram595_rightRows.map Grid.ofRows
theorem box27686_27_gram595_right_eq : splitChild? row27686Orientation.signs box27686_27_gram595_run0 0 0 1 10 (140815585001297) true = box27686_27_gram595_right := by decide +kernel

theorem box27686_27_gram596_run : box27686_27_gram595_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram595_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram595_left

def box27686_27_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram595_left 0 0 3 7 (-14799633971490) false).map Grid.toRows)
def box27686_27_gram596_left : Option (Grid 12) := box27686_27_gram596_leftRows.map Grid.ofRows
theorem box27686_27_gram596_left_eq : splitChild? row27686Orientation.signs box27686_27_gram595_left 0 0 3 7 (-14799633971490) false = box27686_27_gram596_left := by decide +kernel

def box27686_27_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram595_left 0 0 3 7 (-14799633971490) true).map Grid.toRows)
def box27686_27_gram596_right : Option (Grid 12) := box27686_27_gram596_rightRows.map Grid.ofRows
theorem box27686_27_gram596_right_eq : splitChild? row27686Orientation.signs box27686_27_gram595_left 0 0 3 7 (-14799633971490) true = box27686_27_gram596_right := by decide +kernel

def box27686_27_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram595_right.bind (run row27686Orientation.signs 1 0xa371))).map Grid.toRows)
def box27686_27_gram631_run0 : Option (Grid 12) := box27686_27_gram631_run0Rows.map Grid.ofRows
theorem box27686_27_gram631_run0_eq : (box27686_27_gram595_right.bind (run row27686Orientation.signs 1 0xa371)) = box27686_27_gram631_run0 := by decide +kernel

theorem box27686_27_gram631_run : box27686_27_gram595_right.bind (run row27686Orientation.signs 1 0xa371) = box27686_27_gram631_run0 :=
  box27686_27_gram631_run0_eq

def box27686_27_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram631_run0 0 0 3 7 (-14799633971490) false).map Grid.toRows)
def box27686_27_gram631_left : Option (Grid 12) := box27686_27_gram631_leftRows.map Grid.ofRows
theorem box27686_27_gram631_left_eq : splitChild? row27686Orientation.signs box27686_27_gram631_run0 0 0 3 7 (-14799633971490) false = box27686_27_gram631_left := by decide +kernel

def box27686_27_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram631_run0 0 0 3 7 (-14799633971490) true).map Grid.toRows)
def box27686_27_gram631_right : Option (Grid 12) := box27686_27_gram631_rightRows.map Grid.ofRows
theorem box27686_27_gram631_right_eq : splitChild? row27686Orientation.signs box27686_27_gram631_run0 0 0 3 7 (-14799633971490) true = box27686_27_gram631_right := by decide +kernel

def box27686_27_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram594_right.bind (run row27686Orientation.signs 7 0x9230a941954132704375a4715471))).map Grid.toRows)
def box27686_27_gram668_run0 : Option (Grid 12) := box27686_27_gram668_run0Rows.map Grid.ofRows
theorem box27686_27_gram668_run0_eq : (box27686_27_gram594_right.bind (run row27686Orientation.signs 7 0x9230a941954132704375a4715471)) = box27686_27_gram668_run0 := by decide +kernel

theorem box27686_27_gram668_run : box27686_27_gram594_right.bind (run row27686Orientation.signs 7 0x9230a941954132704375a4715471) = box27686_27_gram668_run0 :=
  box27686_27_gram668_run0_eq

def box27686_27_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram668_run0 0 0 1 10 (140815585001297) false).map Grid.toRows)
def box27686_27_gram668_left : Option (Grid 12) := box27686_27_gram668_leftRows.map Grid.ofRows
theorem box27686_27_gram668_left_eq : splitChild? row27686Orientation.signs box27686_27_gram668_run0 0 0 1 10 (140815585001297) false = box27686_27_gram668_left := by decide +kernel

def box27686_27_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram668_run0 0 0 1 10 (140815585001297) true).map Grid.toRows)
def box27686_27_gram668_right : Option (Grid 12) := box27686_27_gram668_rightRows.map Grid.ofRows
theorem box27686_27_gram668_right_eq : splitChild? row27686Orientation.signs box27686_27_gram668_run0 0 0 1 10 (140815585001297) true = box27686_27_gram668_right := by decide +kernel

def box27686_27_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram668_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_27_gram669_run0 : Option (Grid 12) := box27686_27_gram669_run0Rows.map Grid.ofRows
theorem box27686_27_gram669_run0_eq : (box27686_27_gram668_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_27_gram669_run0 := by decide +kernel

theorem box27686_27_gram669_run : box27686_27_gram668_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_27_gram669_run0 :=
  box27686_27_gram669_run0_eq

def box27686_27_gram669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram669_run0 0 0 3 7 (-14799633971490) false).map Grid.toRows)
def box27686_27_gram669_left : Option (Grid 12) := box27686_27_gram669_leftRows.map Grid.ofRows
theorem box27686_27_gram669_left_eq : splitChild? row27686Orientation.signs box27686_27_gram669_run0 0 0 3 7 (-14799633971490) false = box27686_27_gram669_left := by decide +kernel

def box27686_27_gram669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram669_run0 0 0 3 7 (-14799633971490) true).map Grid.toRows)
def box27686_27_gram669_right : Option (Grid 12) := box27686_27_gram669_rightRows.map Grid.ofRows
theorem box27686_27_gram669_right_eq : splitChild? row27686Orientation.signs box27686_27_gram669_run0 0 0 3 7 (-14799633971490) true = box27686_27_gram669_right := by decide +kernel

def box27686_27_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram669_left.bind (run row27686Orientation.signs 3 0x327075a37031))).map Grid.toRows)
def box27686_27_gram670_run0 : Option (Grid 12) := box27686_27_gram670_run0Rows.map Grid.ofRows
theorem box27686_27_gram670_run0_eq : (box27686_27_gram669_left.bind (run row27686Orientation.signs 3 0x327075a37031)) = box27686_27_gram670_run0 := by decide +kernel

theorem box27686_27_gram670_run : box27686_27_gram669_left.bind (run row27686Orientation.signs 3 0x327075a37031) = box27686_27_gram670_run0 :=
  box27686_27_gram670_run0_eq

def box27686_27_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram670_run0 0 0 1 7 (-84708178831133) false).map Grid.toRows)
def box27686_27_gram670_left : Option (Grid 12) := box27686_27_gram670_leftRows.map Grid.ofRows
theorem box27686_27_gram670_left_eq : splitChild? row27686Orientation.signs box27686_27_gram670_run0 0 0 1 7 (-84708178831133) false = box27686_27_gram670_left := by decide +kernel

def box27686_27_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram670_run0 0 0 1 7 (-84708178831133) true).map Grid.toRows)
def box27686_27_gram670_right : Option (Grid 12) := box27686_27_gram670_rightRows.map Grid.ofRows
theorem box27686_27_gram670_right_eq : splitChild? row27686Orientation.signs box27686_27_gram670_run0 0 0 1 7 (-84708178831133) true = box27686_27_gram670_right := by decide +kernel

theorem box27686_27_gram697_run : box27686_27_gram669_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram669_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram669_right

def box27686_27_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram669_right 0 0 1 7 (-84708178831133) false).map Grid.toRows)
def box27686_27_gram697_left : Option (Grid 12) := box27686_27_gram697_leftRows.map Grid.ofRows
theorem box27686_27_gram697_left_eq : splitChild? row27686Orientation.signs box27686_27_gram669_right 0 0 1 7 (-84708178831133) false = box27686_27_gram697_left := by decide +kernel

def box27686_27_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram669_right 0 0 1 7 (-84708178831133) true).map Grid.toRows)
def box27686_27_gram697_right : Option (Grid 12) := box27686_27_gram697_rightRows.map Grid.ofRows
theorem box27686_27_gram697_right_eq : splitChild? row27686Orientation.signs box27686_27_gram669_right 0 0 1 7 (-84708178831133) true = box27686_27_gram697_right := by decide +kernel

def box27686_27_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram668_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_27_gram722_run0 : Option (Grid 12) := box27686_27_gram722_run0Rows.map Grid.ofRows
theorem box27686_27_gram722_run0_eq : (box27686_27_gram668_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_27_gram722_run0 := by decide +kernel

theorem box27686_27_gram722_run : box27686_27_gram668_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_27_gram722_run0 :=
  box27686_27_gram722_run0_eq

def box27686_27_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram722_run0 0 0 3 7 (-14799633971490) false).map Grid.toRows)
def box27686_27_gram722_left : Option (Grid 12) := box27686_27_gram722_leftRows.map Grid.ofRows
theorem box27686_27_gram722_left_eq : splitChild? row27686Orientation.signs box27686_27_gram722_run0 0 0 3 7 (-14799633971490) false = box27686_27_gram722_left := by decide +kernel

def box27686_27_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram722_run0 0 0 3 7 (-14799633971490) true).map Grid.toRows)
def box27686_27_gram722_right : Option (Grid 12) := box27686_27_gram722_rightRows.map Grid.ofRows
theorem box27686_27_gram722_right_eq : splitChild? row27686Orientation.signs box27686_27_gram722_run0 0 0 3 7 (-14799633971490) true = box27686_27_gram722_right := by decide +kernel

theorem box27686_27_gram743_run : box27686_27_gram593_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram593_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram593_right

def box27686_27_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram593_right 0 0 1 7 (-96003797649718) false).map Grid.toRows)
def box27686_27_gram743_left : Option (Grid 12) := box27686_27_gram743_leftRows.map Grid.ofRows
theorem box27686_27_gram743_left_eq : splitChild? row27686Orientation.signs box27686_27_gram593_right 0 0 1 7 (-96003797649718) false = box27686_27_gram743_left := by decide +kernel

def box27686_27_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram593_right 0 0 1 7 (-96003797649718) true).map Grid.toRows)
def box27686_27_gram743_right : Option (Grid 12) := box27686_27_gram743_rightRows.map Grid.ofRows
theorem box27686_27_gram743_right_eq : splitChild? row27686Orientation.signs box27686_27_gram593_right 0 0 1 7 (-96003797649718) true = box27686_27_gram743_right := by decide +kernel

def box27686_27_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram743_left.bind (run row27686Orientation.signs 2 0x43755471))).map Grid.toRows)
def box27686_27_gram744_run0 : Option (Grid 12) := box27686_27_gram744_run0Rows.map Grid.ofRows
theorem box27686_27_gram744_run0_eq : (box27686_27_gram743_left.bind (run row27686Orientation.signs 2 0x43755471)) = box27686_27_gram744_run0 := by decide +kernel

theorem box27686_27_gram744_run : box27686_27_gram743_left.bind (run row27686Orientation.signs 2 0x43755471) = box27686_27_gram744_run0 :=
  box27686_27_gram744_run0_eq

def box27686_27_gram744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram744_run0 0 0 1 10 (140815585001297) false).map Grid.toRows)
def box27686_27_gram744_left : Option (Grid 12) := box27686_27_gram744_leftRows.map Grid.ofRows
theorem box27686_27_gram744_left_eq : splitChild? row27686Orientation.signs box27686_27_gram744_run0 0 0 1 10 (140815585001297) false = box27686_27_gram744_left := by decide +kernel

def box27686_27_gram744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram744_run0 0 0 1 10 (140815585001297) true).map Grid.toRows)
def box27686_27_gram744_right : Option (Grid 12) := box27686_27_gram744_rightRows.map Grid.ofRows
theorem box27686_27_gram744_right_eq : splitChild? row27686Orientation.signs box27686_27_gram744_run0 0 0 1 10 (140815585001297) true = box27686_27_gram744_right := by decide +kernel

def box27686_27_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram744_right.bind (run row27686Orientation.signs 1 0x9541))).map Grid.toRows)
def box27686_27_gram766_run0 : Option (Grid 12) := box27686_27_gram766_run0Rows.map Grid.ofRows
theorem box27686_27_gram766_run0_eq : (box27686_27_gram744_right.bind (run row27686Orientation.signs 1 0x9541)) = box27686_27_gram766_run0 := by decide +kernel

theorem box27686_27_gram766_run : box27686_27_gram744_right.bind (run row27686Orientation.signs 1 0x9541) = box27686_27_gram766_run0 :=
  box27686_27_gram766_run0_eq

def box27686_27_gram766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram766_run0 0 0 3 7 (8754010218727) false).map Grid.toRows)
def box27686_27_gram766_left : Option (Grid 12) := box27686_27_gram766_leftRows.map Grid.ofRows
theorem box27686_27_gram766_left_eq : splitChild? row27686Orientation.signs box27686_27_gram766_run0 0 0 3 7 (8754010218727) false = box27686_27_gram766_left := by decide +kernel

def box27686_27_gram766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram766_run0 0 0 3 7 (8754010218727) true).map Grid.toRows)
def box27686_27_gram766_right : Option (Grid 12) := box27686_27_gram766_rightRows.map Grid.ofRows
theorem box27686_27_gram766_right_eq : splitChild? row27686Orientation.signs box27686_27_gram766_run0 0 0 3 7 (8754010218727) true = box27686_27_gram766_right := by decide +kernel

def box27686_27_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram743_right.bind (run row27686Orientation.signs 6 0x95419230327043a7a471a371))).map Grid.toRows)
def box27686_27_gram805_run0 : Option (Grid 12) := box27686_27_gram805_run0Rows.map Grid.ofRows
theorem box27686_27_gram805_run0_eq : (box27686_27_gram743_right.bind (run row27686Orientation.signs 6 0x95419230327043a7a471a371)) = box27686_27_gram805_run0 := by decide +kernel

theorem box27686_27_gram805_run : box27686_27_gram743_right.bind (run row27686Orientation.signs 6 0x95419230327043a7a471a371) = box27686_27_gram805_run0 :=
  box27686_27_gram805_run0_eq

def box27686_27_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram805_run0 0 0 1 10 (140815585001297) false).map Grid.toRows)
def box27686_27_gram805_left : Option (Grid 12) := box27686_27_gram805_leftRows.map Grid.ofRows
theorem box27686_27_gram805_left_eq : splitChild? row27686Orientation.signs box27686_27_gram805_run0 0 0 1 10 (140815585001297) false = box27686_27_gram805_left := by decide +kernel

def box27686_27_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram805_run0 0 0 1 10 (140815585001297) true).map Grid.toRows)
def box27686_27_gram805_right : Option (Grid 12) := box27686_27_gram805_rightRows.map Grid.ofRows
theorem box27686_27_gram805_right_eq : splitChild? row27686Orientation.signs box27686_27_gram805_run0 0 0 1 10 (140815585001297) true = box27686_27_gram805_right := by decide +kernel

def box27686_27_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram805_left.bind (run row27686Orientation.signs 3 0xa941954154a1))).map Grid.toRows)
def box27686_27_gram806_run0 : Option (Grid 12) := box27686_27_gram806_run0Rows.map Grid.ofRows
theorem box27686_27_gram806_run0_eq : (box27686_27_gram805_left.bind (run row27686Orientation.signs 3 0xa941954154a1)) = box27686_27_gram806_run0 := by decide +kernel

theorem box27686_27_gram806_run : box27686_27_gram805_left.bind (run row27686Orientation.signs 3 0xa941954154a1) = box27686_27_gram806_run0 :=
  box27686_27_gram806_run0_eq

def box27686_27_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram806_run0 0 0 3 7 (8754010218727) false).map Grid.toRows)
def box27686_27_gram806_left : Option (Grid 12) := box27686_27_gram806_leftRows.map Grid.ofRows
theorem box27686_27_gram806_left_eq : splitChild? row27686Orientation.signs box27686_27_gram806_run0 0 0 3 7 (8754010218727) false = box27686_27_gram806_left := by decide +kernel

def box27686_27_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram806_run0 0 0 3 7 (8754010218727) true).map Grid.toRows)
def box27686_27_gram806_right : Option (Grid 12) := box27686_27_gram806_rightRows.map Grid.ofRows
theorem box27686_27_gram806_right_eq : splitChild? row27686Orientation.signs box27686_27_gram806_run0 0 0 3 7 (8754010218727) true = box27686_27_gram806_right := by decide +kernel

theorem box27686_27_gram807_run : box27686_27_gram806_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram806_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram806_left

def box27686_27_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram806_left 0 0 1 7 (-84708178831133) false).map Grid.toRows)
def box27686_27_gram807_left : Option (Grid 12) := box27686_27_gram807_leftRows.map Grid.ofRows
theorem box27686_27_gram807_left_eq : splitChild? row27686Orientation.signs box27686_27_gram806_left 0 0 1 7 (-84708178831133) false = box27686_27_gram807_left := by decide +kernel

def box27686_27_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram806_left 0 0 1 7 (-84708178831133) true).map Grid.toRows)
def box27686_27_gram807_right : Option (Grid 12) := box27686_27_gram807_rightRows.map Grid.ofRows
theorem box27686_27_gram807_right_eq : splitChild? row27686Orientation.signs box27686_27_gram806_left 0 0 1 7 (-84708178831133) true = box27686_27_gram807_right := by decide +kernel

def box27686_27_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram805_right.bind (run row27686Orientation.signs 2 0xa471a931))).map Grid.toRows)
def box27686_27_gram847_run0 : Option (Grid 12) := box27686_27_gram847_run0Rows.map Grid.ofRows
theorem box27686_27_gram847_run0_eq : (box27686_27_gram805_right.bind (run row27686Orientation.signs 2 0xa471a931)) = box27686_27_gram847_run0 := by decide +kernel

theorem box27686_27_gram847_run : box27686_27_gram805_right.bind (run row27686Orientation.signs 2 0xa471a931) = box27686_27_gram847_run0 :=
  box27686_27_gram847_run0_eq

def box27686_27_gram847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram847_run0 0 0 3 7 (8754010218727) false).map Grid.toRows)
def box27686_27_gram847_left : Option (Grid 12) := box27686_27_gram847_leftRows.map Grid.ofRows
theorem box27686_27_gram847_left_eq : splitChild? row27686Orientation.signs box27686_27_gram847_run0 0 0 3 7 (8754010218727) false = box27686_27_gram847_left := by decide +kernel

def box27686_27_gram847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram847_run0 0 0 3 7 (8754010218727) true).map Grid.toRows)
def box27686_27_gram847_right : Option (Grid 12) := box27686_27_gram847_rightRows.map Grid.ofRows
theorem box27686_27_gram847_right_eq : splitChild? row27686Orientation.signs box27686_27_gram847_run0 0 0 3 7 (8754010218727) true = box27686_27_gram847_right := by decide +kernel

def box27686_27_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram591_right.bind (run row27686Orientation.signs 2 0xa1737031))).map Grid.toRows)
def box27686_27_gram883_run0 : Option (Grid 12) := box27686_27_gram883_run0Rows.map Grid.ofRows
theorem box27686_27_gram883_run0_eq : (box27686_27_gram591_right.bind (run row27686Orientation.signs 2 0xa1737031)) = box27686_27_gram883_run0 := by decide +kernel

theorem box27686_27_gram883_run : box27686_27_gram591_right.bind (run row27686Orientation.signs 2 0xa1737031) = box27686_27_gram883_run0 :=
  box27686_27_gram883_run0_eq

def box27686_27_gram883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram883_run0 0 0 1 10 (147118806775165) false).map Grid.toRows)
def box27686_27_gram883_left : Option (Grid 12) := box27686_27_gram883_leftRows.map Grid.ofRows
theorem box27686_27_gram883_left_eq : splitChild? row27686Orientation.signs box27686_27_gram883_run0 0 0 1 10 (147118806775165) false = box27686_27_gram883_left := by decide +kernel

def box27686_27_gram883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram883_run0 0 0 1 10 (147118806775165) true).map Grid.toRows)
def box27686_27_gram883_right : Option (Grid 12) := box27686_27_gram883_rightRows.map Grid.ofRows
theorem box27686_27_gram883_right_eq : splitChild? row27686Orientation.signs box27686_27_gram883_run0 0 0 1 10 (147118806775165) true = box27686_27_gram883_right := by decide +kernel

theorem box27686_27_gram884_run : box27686_27_gram883_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram883_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram883_left

def box27686_27_gram884_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram883_left 0 0 3 7 (-3022811876381) false).map Grid.toRows)
def box27686_27_gram884_left : Option (Grid 12) := box27686_27_gram884_leftRows.map Grid.ofRows
theorem box27686_27_gram884_left_eq : splitChild? row27686Orientation.signs box27686_27_gram883_left 0 0 3 7 (-3022811876381) false = box27686_27_gram884_left := by decide +kernel

def box27686_27_gram884_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram883_left 0 0 3 7 (-3022811876381) true).map Grid.toRows)
def box27686_27_gram884_right : Option (Grid 12) := box27686_27_gram884_rightRows.map Grid.ofRows
theorem box27686_27_gram884_right_eq : splitChild? row27686Orientation.signs box27686_27_gram883_left 0 0 3 7 (-3022811876381) true = box27686_27_gram884_right := by decide +kernel

def box27686_27_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram884_left.bind (run row27686Orientation.signs 32 0x43a72173713275a12130321021737132213032102173213032102173213032102173213032102173213032102173a4713210217321303210217332102173213075a3a3713270))).map Grid.toRows)
def box27686_27_gram885_run0 : Option (Grid 12) := box27686_27_gram885_run0Rows.map Grid.ofRows
theorem box27686_27_gram885_run0_eq : (box27686_27_gram884_left.bind (run row27686Orientation.signs 32 0x43a72173713275a12130321021737132213032102173213032102173213032102173213032102173213032102173a4713210217321303210217332102173213075a3a3713270)) = box27686_27_gram885_run0 := by decide +kernel

def box27686_27_gram885_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram885_run0.bind (run row27686Orientation.signs 3 0x43a721737132))).map Grid.toRows)
def box27686_27_gram885_run32 : Option (Grid 12) := box27686_27_gram885_run32Rows.map Grid.ofRows
theorem box27686_27_gram885_run32_eq : (box27686_27_gram885_run0.bind (run row27686Orientation.signs 3 0x43a721737132)) = box27686_27_gram885_run32 := by decide +kernel

theorem box27686_27_gram885_run : box27686_27_gram884_left.bind (run row27686Orientation.signs 35 0x43a72173713275a12130321021737132213032102173213032102173213032102173213032102173213032102173a4713210217321303210217332102173213075a3a3713270) = box27686_27_gram885_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x43a72173713275a12130321021737132213032102173213032102173213032102173213032102173213032102173a4713210217321303210217332102173213075a3a3713270 box27686_27_gram885_run0_eq (box27686_27_gram885_run32_eq)

def box27686_27_gram885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram885_run32 0 0 1 7 (-55401810859452) false).map Grid.toRows)
def box27686_27_gram885_left : Option (Grid 12) := box27686_27_gram885_leftRows.map Grid.ofRows
theorem box27686_27_gram885_left_eq : splitChild? row27686Orientation.signs box27686_27_gram885_run32 0 0 1 7 (-55401810859452) false = box27686_27_gram885_left := by decide +kernel

def box27686_27_gram885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram885_run32 0 0 1 7 (-55401810859452) true).map Grid.toRows)
def box27686_27_gram885_right : Option (Grid 12) := box27686_27_gram885_rightRows.map Grid.ofRows
theorem box27686_27_gram885_right_eq : splitChild? row27686Orientation.signs box27686_27_gram885_run32 0 0 1 7 (-55401810859452) true = box27686_27_gram885_right := by decide +kernel

def box27686_27_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram885_left.bind (run row27686Orientation.signs 7 0x6320a95395414031547143719230))).map Grid.toRows)
def box27686_27_gram886_run0 : Option (Grid 12) := box27686_27_gram886_run0Rows.map Grid.ofRows
theorem box27686_27_gram886_run0_eq : (box27686_27_gram885_left.bind (run row27686Orientation.signs 7 0x6320a95395414031547143719230)) = box27686_27_gram886_run0 := by decide +kernel

theorem box27686_27_gram886_run : box27686_27_gram885_left.bind (run row27686Orientation.signs 7 0x6320a95395414031547143719230) = box27686_27_gram886_run0 :=
  box27686_27_gram886_run0_eq

def box27686_27_gram886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram886_run0 0 0 1 10 (132856921031026) false).map Grid.toRows)
def box27686_27_gram886_left : Option (Grid 12) := box27686_27_gram886_leftRows.map Grid.ofRows
theorem box27686_27_gram886_left_eq : splitChild? row27686Orientation.signs box27686_27_gram886_run0 0 0 1 10 (132856921031026) false = box27686_27_gram886_left := by decide +kernel

def box27686_27_gram886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram886_run0 0 0 1 10 (132856921031026) true).map Grid.toRows)
def box27686_27_gram886_right : Option (Grid 12) := box27686_27_gram886_rightRows.map Grid.ofRows
theorem box27686_27_gram886_right_eq : splitChild? row27686Orientation.signs box27686_27_gram886_run0 0 0 1 10 (132856921031026) true = box27686_27_gram886_right := by decide +kernel

def box27686_27_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram884_right.bind (run row27686Orientation.signs 1 0x3270))).map Grid.toRows)
def box27686_27_gram908_run0 : Option (Grid 12) := box27686_27_gram908_run0Rows.map Grid.ofRows
theorem box27686_27_gram908_run0_eq : (box27686_27_gram884_right.bind (run row27686Orientation.signs 1 0x3270)) = box27686_27_gram908_run0 := by decide +kernel

theorem box27686_27_gram908_run : box27686_27_gram884_right.bind (run row27686Orientation.signs 1 0x3270) = box27686_27_gram908_run0 :=
  box27686_27_gram908_run0_eq

def box27686_27_gram908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram908_run0 0 0 1 7 (-50821322375376) false).map Grid.toRows)
def box27686_27_gram908_left : Option (Grid 12) := box27686_27_gram908_leftRows.map Grid.ofRows
theorem box27686_27_gram908_left_eq : splitChild? row27686Orientation.signs box27686_27_gram908_run0 0 0 1 7 (-50821322375376) false = box27686_27_gram908_left := by decide +kernel

def box27686_27_gram908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram908_run0 0 0 1 7 (-50821322375376) true).map Grid.toRows)
def box27686_27_gram908_right : Option (Grid 12) := box27686_27_gram908_rightRows.map Grid.ofRows
theorem box27686_27_gram908_right_eq : splitChild? row27686Orientation.signs box27686_27_gram908_run0 0 0 1 7 (-50821322375376) true = box27686_27_gram908_right := by decide +kernel

def box27686_27_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram908_left.bind (run row27686Orientation.signs 22 0x32102173213032102173321021732130321021733210217332102173a9319230321043a72173a471a3712130))).map Grid.toRows)
def box27686_27_gram909_run0 : Option (Grid 12) := box27686_27_gram909_run0Rows.map Grid.ofRows
theorem box27686_27_gram909_run0_eq : (box27686_27_gram908_left.bind (run row27686Orientation.signs 22 0x32102173213032102173321021732130321021733210217332102173a9319230321043a72173a471a3712130)) = box27686_27_gram909_run0 := by decide +kernel

theorem box27686_27_gram909_run : box27686_27_gram908_left.bind (run row27686Orientation.signs 22 0x32102173213032102173321021732130321021733210217332102173a9319230321043a72173a471a3712130) = box27686_27_gram909_run0 :=
  box27686_27_gram909_run0_eq

def box27686_27_gram909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram909_run0 0 0 1 10 (132856921031026) false).map Grid.toRows)
def box27686_27_gram909_left : Option (Grid 12) := box27686_27_gram909_leftRows.map Grid.ofRows
theorem box27686_27_gram909_left_eq : splitChild? row27686Orientation.signs box27686_27_gram909_run0 0 0 1 10 (132856921031026) false = box27686_27_gram909_left := by decide +kernel

def box27686_27_gram909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram909_run0 0 0 1 10 (132856921031026) true).map Grid.toRows)
def box27686_27_gram909_right : Option (Grid 12) := box27686_27_gram909_rightRows.map Grid.ofRows
theorem box27686_27_gram909_right_eq : splitChild? row27686Orientation.signs box27686_27_gram909_run0 0 0 1 10 (132856921031026) true = box27686_27_gram909_right := by decide +kernel

theorem box27686_27_gram910_run : box27686_27_gram909_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram909_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram909_left

def box27686_27_gram910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram909_left 0 0 3 7 (8754010218727) false).map Grid.toRows)
def box27686_27_gram910_left : Option (Grid 12) := box27686_27_gram910_leftRows.map Grid.ofRows
theorem box27686_27_gram910_left_eq : splitChild? row27686Orientation.signs box27686_27_gram909_left 0 0 3 7 (8754010218727) false = box27686_27_gram910_left := by decide +kernel

def box27686_27_gram910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram909_left 0 0 3 7 (8754010218727) true).map Grid.toRows)
def box27686_27_gram910_right : Option (Grid 12) := box27686_27_gram910_rightRows.map Grid.ofRows
theorem box27686_27_gram910_right_eq : splitChild? row27686Orientation.signs box27686_27_gram909_left 0 0 3 7 (8754010218727) true = box27686_27_gram910_right := by decide +kernel

def box27686_27_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram909_right.bind (run row27686Orientation.signs 7 0x6320605250315273537187a175a1))).map Grid.toRows)
def box27686_27_gram935_run0 : Option (Grid 12) := box27686_27_gram935_run0Rows.map Grid.ofRows
theorem box27686_27_gram935_run0_eq : (box27686_27_gram909_right.bind (run row27686Orientation.signs 7 0x6320605250315273537187a175a1)) = box27686_27_gram935_run0 := by decide +kernel

theorem box27686_27_gram935_run : box27686_27_gram909_right.bind (run row27686Orientation.signs 7 0x6320605250315273537187a175a1) = box27686_27_gram935_run0 :=
  box27686_27_gram935_run0_eq

def box27686_27_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram935_run0 0 0 3 7 (8754010218727) false).map Grid.toRows)
def box27686_27_gram935_left : Option (Grid 12) := box27686_27_gram935_leftRows.map Grid.ofRows
theorem box27686_27_gram935_left_eq : splitChild? row27686Orientation.signs box27686_27_gram935_run0 0 0 3 7 (8754010218727) false = box27686_27_gram935_left := by decide +kernel

def box27686_27_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram935_run0 0 0 3 7 (8754010218727) true).map Grid.toRows)
def box27686_27_gram935_right : Option (Grid 12) := box27686_27_gram935_rightRows.map Grid.ofRows
theorem box27686_27_gram935_right_eq : splitChild? row27686Orientation.signs box27686_27_gram935_run0 0 0 3 7 (8754010218727) true = box27686_27_gram935_right := by decide +kernel

def box27686_27_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram935_right.bind (run row27686Orientation.signs 4 0x2173213032102173))).map Grid.toRows)
def box27686_27_gram943_run0 : Option (Grid 12) := box27686_27_gram943_run0Rows.map Grid.ofRows
theorem box27686_27_gram943_run0_eq : (box27686_27_gram935_right.bind (run row27686Orientation.signs 4 0x2173213032102173)) = box27686_27_gram943_run0 := by decide +kernel

theorem box27686_27_gram943_run : box27686_27_gram935_right.bind (run row27686Orientation.signs 4 0x2173213032102173) = box27686_27_gram943_run0 :=
  box27686_27_gram943_run0_eq

def box27686_27_gram943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram943_run0 0 0 1 7 (-62116941193962) false).map Grid.toRows)
def box27686_27_gram943_left : Option (Grid 12) := box27686_27_gram943_leftRows.map Grid.ofRows
theorem box27686_27_gram943_left_eq : splitChild? row27686Orientation.signs box27686_27_gram943_run0 0 0 1 7 (-62116941193962) false = box27686_27_gram943_left := by decide +kernel

def box27686_27_gram943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram943_run0 0 0 1 7 (-62116941193962) true).map Grid.toRows)
def box27686_27_gram943_right : Option (Grid 12) := box27686_27_gram943_rightRows.map Grid.ofRows
theorem box27686_27_gram943_right_eq : splitChild? row27686Orientation.signs box27686_27_gram943_run0 0 0 1 7 (-62116941193962) true = box27686_27_gram943_right := by decide +kernel

theorem box27686_27_gram974_run : box27686_27_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram0_right

def box27686_27_gram974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram0_right 0 0 3 7 (114745409074704) false).map Grid.toRows)
def box27686_27_gram974_left : Option (Grid 12) := box27686_27_gram974_leftRows.map Grid.ofRows
theorem box27686_27_gram974_left_eq : splitChild? row27686Orientation.signs box27686_27_gram0_right 0 0 3 7 (114745409074704) false = box27686_27_gram974_left := by decide +kernel

def box27686_27_gram974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram0_right 0 0 3 7 (114745409074704) true).map Grid.toRows)
def box27686_27_gram974_right : Option (Grid 12) := box27686_27_gram974_rightRows.map Grid.ofRows
theorem box27686_27_gram974_right_eq : splitChild? row27686Orientation.signs box27686_27_gram0_right 0 0 3 7 (114745409074704) true = box27686_27_gram974_right := by decide +kernel

theorem box27686_27_gram975_run : box27686_27_gram974_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram974_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram974_left

def box27686_27_gram975_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram974_left 0 0 1 10 (118595035286888) false).map Grid.toRows)
def box27686_27_gram975_left : Option (Grid 12) := box27686_27_gram975_leftRows.map Grid.ofRows
theorem box27686_27_gram975_left_eq : splitChild? row27686Orientation.signs box27686_27_gram974_left 0 0 1 10 (118595035286888) false = box27686_27_gram975_left := by decide +kernel

def box27686_27_gram975_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram974_left 0 0 1 10 (118595035286888) true).map Grid.toRows)
def box27686_27_gram975_right : Option (Grid 12) := box27686_27_gram975_rightRows.map Grid.ofRows
theorem box27686_27_gram975_right_eq : splitChild? row27686Orientation.signs box27686_27_gram974_left 0 0 1 10 (118595035286888) true = box27686_27_gram975_right := by decide +kernel

theorem box27686_27_gram976_run : box27686_27_gram975_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram975_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram975_left

def box27686_27_gram976_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram975_left 0 0 1 7 (-117721770385782) false).map Grid.toRows)
def box27686_27_gram976_left : Option (Grid 12) := box27686_27_gram976_leftRows.map Grid.ofRows
theorem box27686_27_gram976_left_eq : splitChild? row27686Orientation.signs box27686_27_gram975_left 0 0 1 7 (-117721770385782) false = box27686_27_gram976_left := by decide +kernel

def box27686_27_gram976_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram975_left 0 0 1 7 (-117721770385782) true).map Grid.toRows)
def box27686_27_gram976_right : Option (Grid 12) := box27686_27_gram976_rightRows.map Grid.ofRows
theorem box27686_27_gram976_right_eq : splitChild? row27686Orientation.signs box27686_27_gram975_left 0 0 1 7 (-117721770385782) true = box27686_27_gram976_right := by decide +kernel

theorem box27686_27_gram1012_run : box27686_27_gram976_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram976_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram976_right

def box27686_27_gram1012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram976_right 0 0 3 7 (67638120694270) false).map Grid.toRows)
def box27686_27_gram1012_left : Option (Grid 12) := box27686_27_gram1012_leftRows.map Grid.ofRows
theorem box27686_27_gram1012_left_eq : splitChild? row27686Orientation.signs box27686_27_gram976_right 0 0 3 7 (67638120694270) false = box27686_27_gram1012_left := by decide +kernel

def box27686_27_gram1012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram976_right 0 0 3 7 (67638120694270) true).map Grid.toRows)
def box27686_27_gram1012_right : Option (Grid 12) := box27686_27_gram1012_rightRows.map Grid.ofRows
theorem box27686_27_gram1012_right_eq : splitChild? row27686Orientation.signs box27686_27_gram976_right 0 0 3 7 (67638120694270) true = box27686_27_gram1012_right := by decide +kernel

theorem box27686_27_gram1013_run : box27686_27_gram1012_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1012_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1012_left

def box27686_27_gram1013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1012_left 0 0 1 10 (73412560012546) false).map Grid.toRows)
def box27686_27_gram1013_left : Option (Grid 12) := box27686_27_gram1013_leftRows.map Grid.ofRows
theorem box27686_27_gram1013_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1012_left 0 0 1 10 (73412560012546) false = box27686_27_gram1013_left := by decide +kernel

def box27686_27_gram1013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1012_left 0 0 1 10 (73412560012546) true).map Grid.toRows)
def box27686_27_gram1013_right : Option (Grid 12) := box27686_27_gram1013_rightRows.map Grid.ofRows
theorem box27686_27_gram1013_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1012_left 0 0 1 10 (73412560012546) true = box27686_27_gram1013_right := by decide +kernel

theorem box27686_27_gram1014_run : box27686_27_gram1013_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1013_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1013_left

def box27686_27_gram1014_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1013_left 0 0 1 7 (-72975927561993) false).map Grid.toRows)
def box27686_27_gram1014_left : Option (Grid 12) := box27686_27_gram1014_leftRows.map Grid.ofRows
theorem box27686_27_gram1014_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1013_left 0 0 1 7 (-72975927561993) false = box27686_27_gram1014_left := by decide +kernel

def box27686_27_gram1014_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1013_left 0 0 1 7 (-72975927561993) true).map Grid.toRows)
def box27686_27_gram1014_right : Option (Grid 12) := box27686_27_gram1014_rightRows.map Grid.ofRows
theorem box27686_27_gram1014_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1013_left 0 0 1 7 (-72975927561993) true = box27686_27_gram1014_right := by decide +kernel

theorem box27686_27_gram1050_run : box27686_27_gram1014_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1014_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1014_right

def box27686_27_gram1050_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1014_right 0 0 3 7 (44084476504053) false).map Grid.toRows)
def box27686_27_gram1050_left : Option (Grid 12) := box27686_27_gram1050_leftRows.map Grid.ofRows
theorem box27686_27_gram1050_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1014_right 0 0 3 7 (44084476504053) false = box27686_27_gram1050_left := by decide +kernel

def box27686_27_gram1050_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1014_right 0 0 3 7 (44084476504053) true).map Grid.toRows)
def box27686_27_gram1050_right : Option (Grid 12) := box27686_27_gram1050_rightRows.map Grid.ofRows
theorem box27686_27_gram1050_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1014_right 0 0 3 7 (44084476504053) true = box27686_27_gram1050_right := by decide +kernel

theorem box27686_27_gram1051_run : box27686_27_gram1050_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1050_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1050_left

def box27686_27_gram1051_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1050_left 0 0 1 10 (50821322375375) false).map Grid.toRows)
def box27686_27_gram1051_left : Option (Grid 12) := box27686_27_gram1051_leftRows.map Grid.ofRows
theorem box27686_27_gram1051_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1050_left 0 0 1 10 (50821322375375) false = box27686_27_gram1051_left := by decide +kernel

def box27686_27_gram1051_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1050_left 0 0 1 10 (50821322375375) true).map Grid.toRows)
def box27686_27_gram1051_right : Option (Grid 12) := box27686_27_gram1051_rightRows.map Grid.ofRows
theorem box27686_27_gram1051_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1050_left 0 0 1 10 (50821322375375) true = box27686_27_gram1051_right := by decide +kernel

theorem box27686_27_gram1074_run : box27686_27_gram1050_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1050_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1050_right

def box27686_27_gram1074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1050_right 0 0 1 10 (50821322375375) false).map Grid.toRows)
def box27686_27_gram1074_left : Option (Grid 12) := box27686_27_gram1074_leftRows.map Grid.ofRows
theorem box27686_27_gram1074_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1050_right 0 0 1 10 (50821322375375) false = box27686_27_gram1074_left := by decide +kernel

def box27686_27_gram1074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1050_right 0 0 1 10 (50821322375375) true).map Grid.toRows)
def box27686_27_gram1074_right : Option (Grid 12) := box27686_27_gram1074_rightRows.map Grid.ofRows
theorem box27686_27_gram1074_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1050_right 0 0 1 10 (50821322375375) true = box27686_27_gram1074_right := by decide +kernel

theorem box27686_27_gram1090_run : box27686_27_gram1074_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1074_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1074_right

def box27686_27_gram1090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1074_right 0 0 1 7 (-50603006150099) false).map Grid.toRows)
def box27686_27_gram1090_left : Option (Grid 12) := box27686_27_gram1090_leftRows.map Grid.ofRows
theorem box27686_27_gram1090_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1074_right 0 0 1 7 (-50603006150099) false = box27686_27_gram1090_left := by decide +kernel

def box27686_27_gram1090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1074_right 0 0 1 7 (-50603006150099) true).map Grid.toRows)
def box27686_27_gram1090_right : Option (Grid 12) := box27686_27_gram1090_rightRows.map Grid.ofRows
theorem box27686_27_gram1090_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1074_right 0 0 1 7 (-50603006150099) true = box27686_27_gram1090_right := by decide +kernel

theorem box27686_27_gram1107_run : box27686_27_gram1013_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1013_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1013_right

def box27686_27_gram1107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1013_right 0 0 1 7 (-72975927561993) false).map Grid.toRows)
def box27686_27_gram1107_left : Option (Grid 12) := box27686_27_gram1107_leftRows.map Grid.ofRows
theorem box27686_27_gram1107_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1013_right 0 0 1 7 (-72975927561993) false = box27686_27_gram1107_left := by decide +kernel

def box27686_27_gram1107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1013_right 0 0 1 7 (-72975927561993) true).map Grid.toRows)
def box27686_27_gram1107_right : Option (Grid 12) := box27686_27_gram1107_rightRows.map Grid.ofRows
theorem box27686_27_gram1107_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1013_right 0 0 1 7 (-72975927561993) true = box27686_27_gram1107_right := by decide +kernel

theorem box27686_27_gram1108_run : box27686_27_gram1107_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1107_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1107_left

def box27686_27_gram1108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1107_left 0 0 3 7 (44084476504053) false).map Grid.toRows)
def box27686_27_gram1108_left : Option (Grid 12) := box27686_27_gram1108_leftRows.map Grid.ofRows
theorem box27686_27_gram1108_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1107_left 0 0 3 7 (44084476504053) false = box27686_27_gram1108_left := by decide +kernel

def box27686_27_gram1108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1107_left 0 0 3 7 (44084476504053) true).map Grid.toRows)
def box27686_27_gram1108_right : Option (Grid 12) := box27686_27_gram1108_rightRows.map Grid.ofRows
theorem box27686_27_gram1108_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1107_left 0 0 3 7 (44084476504053) true = box27686_27_gram1108_right := by decide +kernel

theorem box27686_27_gram1161_run : box27686_27_gram1107_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1107_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1107_right

def box27686_27_gram1161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1107_right 0 0 3 7 (44084476504053) false).map Grid.toRows)
def box27686_27_gram1161_left : Option (Grid 12) := box27686_27_gram1161_leftRows.map Grid.ofRows
theorem box27686_27_gram1161_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1107_right 0 0 3 7 (44084476504053) false = box27686_27_gram1161_left := by decide +kernel

def box27686_27_gram1161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1107_right 0 0 3 7 (44084476504053) true).map Grid.toRows)
def box27686_27_gram1161_right : Option (Grid 12) := box27686_27_gram1161_rightRows.map Grid.ofRows
theorem box27686_27_gram1161_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1107_right 0 0 3 7 (44084476504053) true = box27686_27_gram1161_right := by decide +kernel

def box27686_27_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1161_left.bind (run row27686Orientation.signs 1 0x2130))).map Grid.toRows)
def box27686_27_gram1162_run0 : Option (Grid 12) := box27686_27_gram1162_run0Rows.map Grid.ofRows
theorem box27686_27_gram1162_run0_eq : (box27686_27_gram1161_left.bind (run row27686Orientation.signs 1 0x2130)) = box27686_27_gram1162_run0 := by decide +kernel

theorem box27686_27_gram1162_run : box27686_27_gram1161_left.bind (run row27686Orientation.signs 1 0x2130) = box27686_27_gram1162_run0 :=
  box27686_27_gram1162_run0_eq

def box27686_27_gram1162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1162_run0 0 0 1 10 (96003797649717) false).map Grid.toRows)
def box27686_27_gram1162_left : Option (Grid 12) := box27686_27_gram1162_leftRows.map Grid.ofRows
theorem box27686_27_gram1162_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1162_run0 0 0 1 10 (96003797649717) false = box27686_27_gram1162_left := by decide +kernel

def box27686_27_gram1162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1162_run0 0 0 1 10 (96003797649717) true).map Grid.toRows)
def box27686_27_gram1162_right : Option (Grid 12) := box27686_27_gram1162_rightRows.map Grid.ofRows
theorem box27686_27_gram1162_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1162_run0 0 0 1 10 (96003797649717) true = box27686_27_gram1162_right := by decide +kernel

theorem box27686_27_gram1163_run : box27686_27_gram1162_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1162_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1162_left

def box27686_27_gram1163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1162_left 0 0 1 7 (-50603006150099) false).map Grid.toRows)
def box27686_27_gram1163_left : Option (Grid 12) := box27686_27_gram1163_leftRows.map Grid.ofRows
theorem box27686_27_gram1163_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1162_left 0 0 1 7 (-50603006150099) false = box27686_27_gram1163_left := by decide +kernel

def box27686_27_gram1163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1162_left 0 0 1 7 (-50603006150099) true).map Grid.toRows)
def box27686_27_gram1163_right : Option (Grid 12) := box27686_27_gram1163_rightRows.map Grid.ofRows
theorem box27686_27_gram1163_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1162_left 0 0 1 7 (-50603006150099) true = box27686_27_gram1163_right := by decide +kernel

theorem box27686_27_gram1186_run : box27686_27_gram1162_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1162_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1162_right

def box27686_27_gram1186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1162_right 0 0 1 7 (-50603006150099) false).map Grid.toRows)
def box27686_27_gram1186_left : Option (Grid 12) := box27686_27_gram1186_leftRows.map Grid.ofRows
theorem box27686_27_gram1186_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1162_right 0 0 1 7 (-50603006150099) false = box27686_27_gram1186_left := by decide +kernel

def box27686_27_gram1186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1162_right 0 0 1 7 (-50603006150099) true).map Grid.toRows)
def box27686_27_gram1186_right : Option (Grid 12) := box27686_27_gram1186_rightRows.map Grid.ofRows
theorem box27686_27_gram1186_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1162_right 0 0 1 7 (-50603006150099) true = box27686_27_gram1186_right := by decide +kernel

def box27686_27_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1186_left.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
def box27686_27_gram1187_run0 : Option (Grid 12) := box27686_27_gram1187_run0Rows.map Grid.ofRows
theorem box27686_27_gram1187_run0_eq : (box27686_27_gram1186_left.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_27_gram1187_run0 := by decide +kernel

theorem box27686_27_gram1187_run : box27686_27_gram1186_left.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_27_gram1187_run0 :=
  box27686_27_gram1187_run0_eq

def box27686_27_gram1187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1187_run0 0 0 3 7 (32307654408944) false).map Grid.toRows)
def box27686_27_gram1187_left : Option (Grid 12) := box27686_27_gram1187_leftRows.map Grid.ofRows
theorem box27686_27_gram1187_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1187_run0 0 0 3 7 (32307654408944) false = box27686_27_gram1187_left := by decide +kernel

def box27686_27_gram1187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1187_run0 0 0 3 7 (32307654408944) true).map Grid.toRows)
def box27686_27_gram1187_right : Option (Grid 12) := box27686_27_gram1187_rightRows.map Grid.ofRows
theorem box27686_27_gram1187_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1187_run0 0 0 3 7 (32307654408944) true = box27686_27_gram1187_right := by decide +kernel

def box27686_27_gram1208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1186_right.bind (run row27686Orientation.signs 13 0x63723210217321303210217332102173321053712130321075a1))).map Grid.toRows)
def box27686_27_gram1208_run0 : Option (Grid 12) := box27686_27_gram1208_run0Rows.map Grid.ofRows
theorem box27686_27_gram1208_run0_eq : (box27686_27_gram1186_right.bind (run row27686Orientation.signs 13 0x63723210217321303210217332102173321053712130321075a1)) = box27686_27_gram1208_run0 := by decide +kernel

theorem box27686_27_gram1208_run : box27686_27_gram1186_right.bind (run row27686Orientation.signs 13 0x63723210217321303210217332102173321053712130321075a1) = box27686_27_gram1208_run0 :=
  box27686_27_gram1208_run0_eq

def box27686_27_gram1208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1208_run0 0 0 3 7 (32307654408944) false).map Grid.toRows)
def box27686_27_gram1208_left : Option (Grid 12) := box27686_27_gram1208_leftRows.map Grid.ofRows
theorem box27686_27_gram1208_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1208_run0 0 0 3 7 (32307654408944) false = box27686_27_gram1208_left := by decide +kernel

def box27686_27_gram1208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1208_run0 0 0 3 7 (32307654408944) true).map Grid.toRows)
def box27686_27_gram1208_right : Option (Grid 12) := box27686_27_gram1208_rightRows.map Grid.ofRows
theorem box27686_27_gram1208_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1208_run0 0 0 3 7 (32307654408944) true = box27686_27_gram1208_right := by decide +kernel

theorem box27686_27_gram1227_run : box27686_27_gram1161_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1161_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1161_right

def box27686_27_gram1227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1161_right 0 0 1 10 (96003797649717) false).map Grid.toRows)
def box27686_27_gram1227_left : Option (Grid 12) := box27686_27_gram1227_leftRows.map Grid.ofRows
theorem box27686_27_gram1227_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1161_right 0 0 1 10 (96003797649717) false = box27686_27_gram1227_left := by decide +kernel

def box27686_27_gram1227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1161_right 0 0 1 10 (96003797649717) true).map Grid.toRows)
def box27686_27_gram1227_right : Option (Grid 12) := box27686_27_gram1227_rightRows.map Grid.ofRows
theorem box27686_27_gram1227_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1161_right 0 0 1 10 (96003797649717) true = box27686_27_gram1227_right := by decide +kernel

theorem box27686_27_gram1228_run : box27686_27_gram1227_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1227_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1227_left

def box27686_27_gram1228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1227_left 0 0 1 7 (-50603006150099) false).map Grid.toRows)
def box27686_27_gram1228_left : Option (Grid 12) := box27686_27_gram1228_leftRows.map Grid.ofRows
theorem box27686_27_gram1228_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1227_left 0 0 1 7 (-50603006150099) false = box27686_27_gram1228_left := by decide +kernel

def box27686_27_gram1228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1227_left 0 0 1 7 (-50603006150099) true).map Grid.toRows)
def box27686_27_gram1228_right : Option (Grid 12) := box27686_27_gram1228_rightRows.map Grid.ofRows
theorem box27686_27_gram1228_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1227_left 0 0 1 7 (-50603006150099) true = box27686_27_gram1228_right := by decide +kernel

def box27686_27_gram1234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1228_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_27_gram1234_run0 : Option (Grid 12) := box27686_27_gram1234_run0Rows.map Grid.ofRows
theorem box27686_27_gram1234_run0_eq : (box27686_27_gram1228_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_27_gram1234_run0 := by decide +kernel

theorem box27686_27_gram1234_run : box27686_27_gram1228_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_27_gram1234_run0 :=
  box27686_27_gram1234_run0_eq

def box27686_27_gram1234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1234_run0 0 0 3 7 (55861298599161) false).map Grid.toRows)
def box27686_27_gram1234_left : Option (Grid 12) := box27686_27_gram1234_leftRows.map Grid.ofRows
theorem box27686_27_gram1234_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1234_run0 0 0 3 7 (55861298599161) false = box27686_27_gram1234_left := by decide +kernel

def box27686_27_gram1234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1234_run0 0 0 3 7 (55861298599161) true).map Grid.toRows)
def box27686_27_gram1234_right : Option (Grid 12) := box27686_27_gram1234_rightRows.map Grid.ofRows
theorem box27686_27_gram1234_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1234_run0 0 0 3 7 (55861298599161) true = box27686_27_gram1234_right := by decide +kernel

theorem box27686_27_gram1257_run : box27686_27_gram1227_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1227_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1227_right

def box27686_27_gram1257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1227_right 0 0 1 7 (-50603006150099) false).map Grid.toRows)
def box27686_27_gram1257_left : Option (Grid 12) := box27686_27_gram1257_leftRows.map Grid.ofRows
theorem box27686_27_gram1257_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1227_right 0 0 1 7 (-50603006150099) false = box27686_27_gram1257_left := by decide +kernel

def box27686_27_gram1257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1227_right 0 0 1 7 (-50603006150099) true).map Grid.toRows)
def box27686_27_gram1257_right : Option (Grid 12) := box27686_27_gram1257_rightRows.map Grid.ofRows
theorem box27686_27_gram1257_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1227_right 0 0 1 7 (-50603006150099) true = box27686_27_gram1257_right := by decide +kernel

def box27686_27_gram1258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1257_left.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
def box27686_27_gram1258_run0 : Option (Grid 12) := box27686_27_gram1258_run0Rows.map Grid.ofRows
theorem box27686_27_gram1258_run0_eq : (box27686_27_gram1257_left.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_27_gram1258_run0 := by decide +kernel

theorem box27686_27_gram1258_run : box27686_27_gram1257_left.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_27_gram1258_run0 :=
  box27686_27_gram1258_run0_eq

def box27686_27_gram1258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1258_run0 0 0 3 7 (55861298599161) false).map Grid.toRows)
def box27686_27_gram1258_left : Option (Grid 12) := box27686_27_gram1258_leftRows.map Grid.ofRows
theorem box27686_27_gram1258_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1258_run0 0 0 3 7 (55861298599161) false = box27686_27_gram1258_left := by decide +kernel

def box27686_27_gram1258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1258_run0 0 0 3 7 (55861298599161) true).map Grid.toRows)
def box27686_27_gram1258_right : Option (Grid 12) := box27686_27_gram1258_rightRows.map Grid.ofRows
theorem box27686_27_gram1258_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1258_run0 0 0 3 7 (55861298599161) true = box27686_27_gram1258_right := by decide +kernel

def box27686_27_gram1277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1257_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_27_gram1277_run0 : Option (Grid 12) := box27686_27_gram1277_run0Rows.map Grid.ofRows
theorem box27686_27_gram1277_run0_eq : (box27686_27_gram1257_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_27_gram1277_run0 := by decide +kernel

theorem box27686_27_gram1277_run : box27686_27_gram1257_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_27_gram1277_run0 :=
  box27686_27_gram1277_run0_eq

def box27686_27_gram1277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1277_run0 0 0 3 7 (55861298599161) false).map Grid.toRows)
def box27686_27_gram1277_left : Option (Grid 12) := box27686_27_gram1277_leftRows.map Grid.ofRows
theorem box27686_27_gram1277_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1277_run0 0 0 3 7 (55861298599161) false = box27686_27_gram1277_left := by decide +kernel

def box27686_27_gram1277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1277_run0 0 0 3 7 (55861298599161) true).map Grid.toRows)
def box27686_27_gram1277_right : Option (Grid 12) := box27686_27_gram1277_rightRows.map Grid.ofRows
theorem box27686_27_gram1277_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1277_run0 0 0 3 7 (55861298599161) true = box27686_27_gram1277_right := by decide +kernel

def box27686_27_gram1293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1277_right.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
def box27686_27_gram1293_run0 : Option (Grid 12) := box27686_27_gram1293_run0Rows.map Grid.ofRows
theorem box27686_27_gram1293_run0_eq : (box27686_27_gram1277_right.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_27_gram1293_run0 := by decide +kernel

theorem box27686_27_gram1293_run : box27686_27_gram1277_right.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_27_gram1293_run0 :=
  box27686_27_gram1293_run0_eq

def box27686_27_gram1293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1293_run0 0 0 1 10 (107299416468302) false).map Grid.toRows)
def box27686_27_gram1293_left : Option (Grid 12) := box27686_27_gram1293_leftRows.map Grid.ofRows
theorem box27686_27_gram1293_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1293_run0 0 0 1 10 (107299416468302) false = box27686_27_gram1293_left := by decide +kernel

def box27686_27_gram1293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1293_run0 0 0 1 10 (107299416468302) true).map Grid.toRows)
def box27686_27_gram1293_right : Option (Grid 12) := box27686_27_gram1293_rightRows.map Grid.ofRows
theorem box27686_27_gram1293_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1293_run0 0 0 1 10 (107299416468302) true = box27686_27_gram1293_right := by decide +kernel

theorem box27686_27_gram1312_run : box27686_27_gram1012_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1012_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1012_right

def box27686_27_gram1312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1012_right 0 0 1 10 (73412560012546) false).map Grid.toRows)
def box27686_27_gram1312_left : Option (Grid 12) := box27686_27_gram1312_leftRows.map Grid.ofRows
theorem box27686_27_gram1312_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1012_right 0 0 1 10 (73412560012546) false = box27686_27_gram1312_left := by decide +kernel

def box27686_27_gram1312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1012_right 0 0 1 10 (73412560012546) true).map Grid.toRows)
def box27686_27_gram1312_right : Option (Grid 12) := box27686_27_gram1312_rightRows.map Grid.ofRows
theorem box27686_27_gram1312_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1012_right 0 0 1 10 (73412560012546) true = box27686_27_gram1312_right := by decide +kernel

theorem box27686_27_gram1313_run : box27686_27_gram1312_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1312_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1312_left

def box27686_27_gram1313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1312_left 0 0 1 7 (-72975927561993) false).map Grid.toRows)
def box27686_27_gram1313_left : Option (Grid 12) := box27686_27_gram1313_leftRows.map Grid.ofRows
theorem box27686_27_gram1313_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1312_left 0 0 1 7 (-72975927561993) false = box27686_27_gram1313_left := by decide +kernel

def box27686_27_gram1313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1312_left 0 0 1 7 (-72975927561993) true).map Grid.toRows)
def box27686_27_gram1313_right : Option (Grid 12) := box27686_27_gram1313_rightRows.map Grid.ofRows
theorem box27686_27_gram1313_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1312_left 0 0 1 7 (-72975927561993) true = box27686_27_gram1313_right := by decide +kernel

theorem box27686_27_gram1327_run : box27686_27_gram1313_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1313_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1313_right

def box27686_27_gram1327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1313_right 0 0 3 7 (91191764884487) false).map Grid.toRows)
def box27686_27_gram1327_left : Option (Grid 12) := box27686_27_gram1327_leftRows.map Grid.ofRows
theorem box27686_27_gram1327_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1313_right 0 0 3 7 (91191764884487) false = box27686_27_gram1327_left := by decide +kernel

def box27686_27_gram1327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1313_right 0 0 3 7 (91191764884487) true).map Grid.toRows)
def box27686_27_gram1327_right : Option (Grid 12) := box27686_27_gram1327_rightRows.map Grid.ofRows
theorem box27686_27_gram1327_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1313_right 0 0 3 7 (91191764884487) true = box27686_27_gram1327_right := by decide +kernel

def box27686_27_gram1328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1327_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_27_gram1328_run0 : Option (Grid 12) := box27686_27_gram1328_run0Rows.map Grid.ofRows
theorem box27686_27_gram1328_run0_eq : (box27686_27_gram1327_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_27_gram1328_run0 := by decide +kernel

theorem box27686_27_gram1328_run : box27686_27_gram1327_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_27_gram1328_run0 :=
  box27686_27_gram1328_run0_eq

def box27686_27_gram1328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1328_run0 0 0 1 10 (50821322375375) false).map Grid.toRows)
def box27686_27_gram1328_left : Option (Grid 12) := box27686_27_gram1328_leftRows.map Grid.ofRows
theorem box27686_27_gram1328_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1328_run0 0 0 1 10 (50821322375375) false = box27686_27_gram1328_left := by decide +kernel

def box27686_27_gram1328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1328_run0 0 0 1 10 (50821322375375) true).map Grid.toRows)
def box27686_27_gram1328_right : Option (Grid 12) := box27686_27_gram1328_rightRows.map Grid.ofRows
theorem box27686_27_gram1328_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1328_run0 0 0 1 10 (50821322375375) true = box27686_27_gram1328_right := by decide +kernel

theorem box27686_27_gram1350_run : box27686_27_gram1328_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1328_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1328_right

def box27686_27_gram1350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1328_right 0 0 1 7 (-50603006150099) false).map Grid.toRows)
def box27686_27_gram1350_left : Option (Grid 12) := box27686_27_gram1350_leftRows.map Grid.ofRows
theorem box27686_27_gram1350_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1328_right 0 0 1 7 (-50603006150099) false = box27686_27_gram1350_left := by decide +kernel

def box27686_27_gram1350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1328_right 0 0 1 7 (-50603006150099) true).map Grid.toRows)
def box27686_27_gram1350_right : Option (Grid 12) := box27686_27_gram1350_rightRows.map Grid.ofRows
theorem box27686_27_gram1350_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1328_right 0 0 1 7 (-50603006150099) true = box27686_27_gram1350_right := by decide +kernel

theorem box27686_27_gram1352_run : box27686_27_gram1350_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1350_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1350_right

def box27686_27_gram1352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1350_right 0 0 3 7 (79414942789378) false).map Grid.toRows)
def box27686_27_gram1352_left : Option (Grid 12) := box27686_27_gram1352_leftRows.map Grid.ofRows
theorem box27686_27_gram1352_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1350_right 0 0 3 7 (79414942789378) false = box27686_27_gram1352_left := by decide +kernel

def box27686_27_gram1352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1350_right 0 0 3 7 (79414942789378) true).map Grid.toRows)
def box27686_27_gram1352_right : Option (Grid 12) := box27686_27_gram1352_rightRows.map Grid.ofRows
theorem box27686_27_gram1352_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1350_right 0 0 3 7 (79414942789378) true = box27686_27_gram1352_right := by decide +kernel

def box27686_27_gram1366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1352_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_27_gram1366_run0 : Option (Grid 12) := box27686_27_gram1366_run0Rows.map Grid.ofRows
theorem box27686_27_gram1366_run0_eq : (box27686_27_gram1352_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_27_gram1366_run0 := by decide +kernel

theorem box27686_27_gram1366_run : box27686_27_gram1352_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_27_gram1366_run0 :=
  box27686_27_gram1366_run0_eq

def box27686_27_gram1366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1366_run0 0 0 1 10 (62116941193960) false).map Grid.toRows)
def box27686_27_gram1366_left : Option (Grid 12) := box27686_27_gram1366_leftRows.map Grid.ofRows
theorem box27686_27_gram1366_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1366_run0 0 0 1 10 (62116941193960) false = box27686_27_gram1366_left := by decide +kernel

def box27686_27_gram1366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1366_run0 0 0 1 10 (62116941193960) true).map Grid.toRows)
def box27686_27_gram1366_right : Option (Grid 12) := box27686_27_gram1366_rightRows.map Grid.ofRows
theorem box27686_27_gram1366_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1366_run0 0 0 1 10 (62116941193960) true = box27686_27_gram1366_right := by decide +kernel

def box27686_27_gram1385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1327_right.bind (run row27686Orientation.signs 2 0x84314371))).map Grid.toRows)
def box27686_27_gram1385_run0 : Option (Grid 12) := box27686_27_gram1385_run0Rows.map Grid.ofRows
theorem box27686_27_gram1385_run0_eq : (box27686_27_gram1327_right.bind (run row27686Orientation.signs 2 0x84314371)) = box27686_27_gram1385_run0 := by decide +kernel

theorem box27686_27_gram1385_run : box27686_27_gram1327_right.bind (run row27686Orientation.signs 2 0x84314371) = box27686_27_gram1385_run0 :=
  box27686_27_gram1385_run0_eq

def box27686_27_gram1385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1385_run0 0 0 1 10 (50821322375375) false).map Grid.toRows)
def box27686_27_gram1385_left : Option (Grid 12) := box27686_27_gram1385_leftRows.map Grid.ofRows
theorem box27686_27_gram1385_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1385_run0 0 0 1 10 (50821322375375) false = box27686_27_gram1385_left := by decide +kernel

def box27686_27_gram1385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1385_run0 0 0 1 10 (50821322375375) true).map Grid.toRows)
def box27686_27_gram1385_right : Option (Grid 12) := box27686_27_gram1385_rightRows.map Grid.ofRows
theorem box27686_27_gram1385_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1385_run0 0 0 1 10 (50821322375375) true = box27686_27_gram1385_right := by decide +kernel

theorem box27686_27_gram1403_run : box27686_27_gram1385_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1385_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1385_right

def box27686_27_gram1403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1385_right 0 0 1 7 (-50603006150099) false).map Grid.toRows)
def box27686_27_gram1403_left : Option (Grid 12) := box27686_27_gram1403_leftRows.map Grid.ofRows
theorem box27686_27_gram1403_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1385_right 0 0 1 7 (-50603006150099) false = box27686_27_gram1403_left := by decide +kernel

def box27686_27_gram1403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1385_right 0 0 1 7 (-50603006150099) true).map Grid.toRows)
def box27686_27_gram1403_right : Option (Grid 12) := box27686_27_gram1403_rightRows.map Grid.ofRows
theorem box27686_27_gram1403_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1385_right 0 0 1 7 (-50603006150099) true = box27686_27_gram1403_right := by decide +kernel

theorem box27686_27_gram1405_run : box27686_27_gram1403_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1403_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1403_right

def box27686_27_gram1405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1403_right 0 0 3 7 (102968586979595) false).map Grid.toRows)
def box27686_27_gram1405_left : Option (Grid 12) := box27686_27_gram1405_leftRows.map Grid.ofRows
theorem box27686_27_gram1405_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1403_right 0 0 3 7 (102968586979595) false = box27686_27_gram1405_left := by decide +kernel

def box27686_27_gram1405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1403_right 0 0 3 7 (102968586979595) true).map Grid.toRows)
def box27686_27_gram1405_right : Option (Grid 12) := box27686_27_gram1405_rightRows.map Grid.ofRows
theorem box27686_27_gram1405_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1403_right 0 0 3 7 (102968586979595) true = box27686_27_gram1405_right := by decide +kernel

def box27686_27_gram1406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1405_left.bind (run row27686Orientation.signs 8 0x9173978398309273807387a132707031))).map Grid.toRows)
def box27686_27_gram1406_run0 : Option (Grid 12) := box27686_27_gram1406_run0Rows.map Grid.ofRows
theorem box27686_27_gram1406_run0_eq : (box27686_27_gram1405_left.bind (run row27686Orientation.signs 8 0x9173978398309273807387a132707031)) = box27686_27_gram1406_run0 := by decide +kernel

theorem box27686_27_gram1406_run : box27686_27_gram1405_left.bind (run row27686Orientation.signs 8 0x9173978398309273807387a132707031) = box27686_27_gram1406_run0 :=
  box27686_27_gram1406_run0_eq

def box27686_27_gram1406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1406_run0 0 0 1 10 (62116941193960) false).map Grid.toRows)
def box27686_27_gram1406_left : Option (Grid 12) := box27686_27_gram1406_leftRows.map Grid.ofRows
theorem box27686_27_gram1406_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1406_run0 0 0 1 10 (62116941193960) false = box27686_27_gram1406_left := by decide +kernel

def box27686_27_gram1406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1406_run0 0 0 1 10 (62116941193960) true).map Grid.toRows)
def box27686_27_gram1406_right : Option (Grid 12) := box27686_27_gram1406_rightRows.map Grid.ofRows
theorem box27686_27_gram1406_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1406_run0 0 0 1 10 (62116941193960) true = box27686_27_gram1406_right := by decide +kernel

theorem box27686_27_gram1446_run : box27686_27_gram1312_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1312_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1312_right

def box27686_27_gram1446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1312_right 0 0 1 7 (-72975927561993) false).map Grid.toRows)
def box27686_27_gram1446_left : Option (Grid 12) := box27686_27_gram1446_leftRows.map Grid.ofRows
theorem box27686_27_gram1446_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1312_right 0 0 1 7 (-72975927561993) false = box27686_27_gram1446_left := by decide +kernel

def box27686_27_gram1446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1312_right 0 0 1 7 (-72975927561993) true).map Grid.toRows)
def box27686_27_gram1446_right : Option (Grid 12) := box27686_27_gram1446_rightRows.map Grid.ofRows
theorem box27686_27_gram1446_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1312_right 0 0 1 7 (-72975927561993) true = box27686_27_gram1446_right := by decide +kernel

theorem box27686_27_gram1492_run : box27686_27_gram1446_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1446_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1446_right

def box27686_27_gram1492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1446_right 0 0 3 7 (91191764884487) false).map Grid.toRows)
def box27686_27_gram1492_left : Option (Grid 12) := box27686_27_gram1492_leftRows.map Grid.ofRows
theorem box27686_27_gram1492_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1446_right 0 0 3 7 (91191764884487) false = box27686_27_gram1492_left := by decide +kernel

def box27686_27_gram1492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1446_right 0 0 3 7 (91191764884487) true).map Grid.toRows)
def box27686_27_gram1492_right : Option (Grid 12) := box27686_27_gram1492_rightRows.map Grid.ofRows
theorem box27686_27_gram1492_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1446_right 0 0 3 7 (91191764884487) true = box27686_27_gram1492_right := by decide +kernel

theorem box27686_27_gram1493_run : box27686_27_gram1492_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1492_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1492_left

def box27686_27_gram1493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1492_left 0 0 1 10 (96003797649717) false).map Grid.toRows)
def box27686_27_gram1493_left : Option (Grid 12) := box27686_27_gram1493_leftRows.map Grid.ofRows
theorem box27686_27_gram1493_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1492_left 0 0 1 10 (96003797649717) false = box27686_27_gram1493_left := by decide +kernel

def box27686_27_gram1493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1492_left 0 0 1 10 (96003797649717) true).map Grid.toRows)
def box27686_27_gram1493_right : Option (Grid 12) := box27686_27_gram1493_rightRows.map Grid.ofRows
theorem box27686_27_gram1493_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1492_left 0 0 1 10 (96003797649717) true = box27686_27_gram1493_right := by decide +kernel

theorem box27686_27_gram1494_run : box27686_27_gram1493_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1493_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1493_left

def box27686_27_gram1494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1493_left 0 0 1 7 (-50603006150099) false).map Grid.toRows)
def box27686_27_gram1494_left : Option (Grid 12) := box27686_27_gram1494_leftRows.map Grid.ofRows
theorem box27686_27_gram1494_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1493_left 0 0 1 7 (-50603006150099) false = box27686_27_gram1494_left := by decide +kernel

def box27686_27_gram1494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1493_left 0 0 1 7 (-50603006150099) true).map Grid.toRows)
def box27686_27_gram1494_right : Option (Grid 12) := box27686_27_gram1494_rightRows.map Grid.ofRows
theorem box27686_27_gram1494_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1493_left 0 0 1 7 (-50603006150099) true = box27686_27_gram1494_right := by decide +kernel

theorem box27686_27_gram1498_run : box27686_27_gram1494_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1494_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1494_right

def box27686_27_gram1498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1494_right 0 0 3 7 (79414942789378) false).map Grid.toRows)
def box27686_27_gram1498_left : Option (Grid 12) := box27686_27_gram1498_leftRows.map Grid.ofRows
theorem box27686_27_gram1498_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1494_right 0 0 3 7 (79414942789378) false = box27686_27_gram1498_left := by decide +kernel

def box27686_27_gram1498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1494_right 0 0 3 7 (79414942789378) true).map Grid.toRows)
def box27686_27_gram1498_right : Option (Grid 12) := box27686_27_gram1498_rightRows.map Grid.ofRows
theorem box27686_27_gram1498_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1494_right 0 0 3 7 (79414942789378) true = box27686_27_gram1498_right := by decide +kernel

def box27686_27_gram1499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1498_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_27_gram1499_run0 : Option (Grid 12) := box27686_27_gram1499_run0Rows.map Grid.ofRows
theorem box27686_27_gram1499_run0_eq : (box27686_27_gram1498_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_27_gram1499_run0 := by decide +kernel

theorem box27686_27_gram1499_run : box27686_27_gram1498_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_27_gram1499_run0 :=
  box27686_27_gram1499_run0_eq

def box27686_27_gram1499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1499_run0 0 0 1 10 (84708178831131) false).map Grid.toRows)
def box27686_27_gram1499_left : Option (Grid 12) := box27686_27_gram1499_leftRows.map Grid.ofRows
theorem box27686_27_gram1499_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1499_run0 0 0 1 10 (84708178831131) false = box27686_27_gram1499_left := by decide +kernel

def box27686_27_gram1499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1499_run0 0 0 1 10 (84708178831131) true).map Grid.toRows)
def box27686_27_gram1499_right : Option (Grid 12) := box27686_27_gram1499_rightRows.map Grid.ofRows
theorem box27686_27_gram1499_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1499_run0 0 0 1 10 (84708178831131) true = box27686_27_gram1499_right := by decide +kernel

def box27686_27_gram1520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1498_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_27_gram1520_run0 : Option (Grid 12) := box27686_27_gram1520_run0Rows.map Grid.ofRows
theorem box27686_27_gram1520_run0_eq : (box27686_27_gram1498_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_27_gram1520_run0 := by decide +kernel

theorem box27686_27_gram1520_run : box27686_27_gram1498_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_27_gram1520_run0 :=
  box27686_27_gram1520_run0_eq

def box27686_27_gram1520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1520_run0 0 0 1 10 (84708178831131) false).map Grid.toRows)
def box27686_27_gram1520_left : Option (Grid 12) := box27686_27_gram1520_leftRows.map Grid.ofRows
theorem box27686_27_gram1520_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1520_run0 0 0 1 10 (84708178831131) false = box27686_27_gram1520_left := by decide +kernel

def box27686_27_gram1520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1520_run0 0 0 1 10 (84708178831131) true).map Grid.toRows)
def box27686_27_gram1520_right : Option (Grid 12) := box27686_27_gram1520_rightRows.map Grid.ofRows
theorem box27686_27_gram1520_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1520_run0 0 0 1 10 (84708178831131) true = box27686_27_gram1520_right := by decide +kernel

theorem box27686_27_gram1543_run : box27686_27_gram1493_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1493_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1493_right

def box27686_27_gram1543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1493_right 0 0 1 7 (-50603006150099) false).map Grid.toRows)
def box27686_27_gram1543_left : Option (Grid 12) := box27686_27_gram1543_leftRows.map Grid.ofRows
theorem box27686_27_gram1543_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1493_right 0 0 1 7 (-50603006150099) false = box27686_27_gram1543_left := by decide +kernel

def box27686_27_gram1543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1493_right 0 0 1 7 (-50603006150099) true).map Grid.toRows)
def box27686_27_gram1543_right : Option (Grid 12) := box27686_27_gram1543_rightRows.map Grid.ofRows
theorem box27686_27_gram1543_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1493_right 0 0 1 7 (-50603006150099) true = box27686_27_gram1543_right := by decide +kernel

def box27686_27_gram1544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1543_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
def box27686_27_gram1544_run0 : Option (Grid 12) := box27686_27_gram1544_run0Rows.map Grid.ofRows
theorem box27686_27_gram1544_run0_eq : (box27686_27_gram1543_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_27_gram1544_run0 := by decide +kernel

theorem box27686_27_gram1544_run : box27686_27_gram1543_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_27_gram1544_run0 :=
  box27686_27_gram1544_run0_eq

def box27686_27_gram1544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1544_run0 0 0 3 7 (79414942789378) false).map Grid.toRows)
def box27686_27_gram1544_left : Option (Grid 12) := box27686_27_gram1544_leftRows.map Grid.ofRows
theorem box27686_27_gram1544_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1544_run0 0 0 3 7 (79414942789378) false = box27686_27_gram1544_left := by decide +kernel

def box27686_27_gram1544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1544_run0 0 0 3 7 (79414942789378) true).map Grid.toRows)
def box27686_27_gram1544_right : Option (Grid 12) := box27686_27_gram1544_rightRows.map Grid.ofRows
theorem box27686_27_gram1544_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1544_run0 0 0 3 7 (79414942789378) true = box27686_27_gram1544_right := by decide +kernel

theorem box27686_27_gram1567_run : box27686_27_gram1543_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1543_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1543_right

def box27686_27_gram1567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1543_right 0 0 3 7 (79414942789378) false).map Grid.toRows)
def box27686_27_gram1567_left : Option (Grid 12) := box27686_27_gram1567_leftRows.map Grid.ofRows
theorem box27686_27_gram1567_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1543_right 0 0 3 7 (79414942789378) false = box27686_27_gram1567_left := by decide +kernel

def box27686_27_gram1567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1543_right 0 0 3 7 (79414942789378) true).map Grid.toRows)
def box27686_27_gram1567_right : Option (Grid 12) := box27686_27_gram1567_rightRows.map Grid.ofRows
theorem box27686_27_gram1567_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1543_right 0 0 3 7 (79414942789378) true = box27686_27_gram1567_right := by decide +kernel

theorem box27686_27_gram1591_run : box27686_27_gram1567_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1567_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1567_right

def box27686_27_gram1591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1567_right 0 0 1 10 (107299416468302) false).map Grid.toRows)
def box27686_27_gram1591_left : Option (Grid 12) := box27686_27_gram1591_leftRows.map Grid.ofRows
theorem box27686_27_gram1591_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1567_right 0 0 1 10 (107299416468302) false = box27686_27_gram1591_left := by decide +kernel

def box27686_27_gram1591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1567_right 0 0 1 10 (107299416468302) true).map Grid.toRows)
def box27686_27_gram1591_right : Option (Grid 12) := box27686_27_gram1591_rightRows.map Grid.ofRows
theorem box27686_27_gram1591_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1567_right 0 0 1 10 (107299416468302) true = box27686_27_gram1591_right := by decide +kernel

theorem box27686_27_gram1622_run : box27686_27_gram1492_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1492_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1492_right

def box27686_27_gram1622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1492_right 0 0 1 10 (96003797649717) false).map Grid.toRows)
def box27686_27_gram1622_left : Option (Grid 12) := box27686_27_gram1622_leftRows.map Grid.ofRows
theorem box27686_27_gram1622_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1492_right 0 0 1 10 (96003797649717) false = box27686_27_gram1622_left := by decide +kernel

def box27686_27_gram1622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1492_right 0 0 1 10 (96003797649717) true).map Grid.toRows)
def box27686_27_gram1622_right : Option (Grid 12) := box27686_27_gram1622_rightRows.map Grid.ofRows
theorem box27686_27_gram1622_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1492_right 0 0 1 10 (96003797649717) true = box27686_27_gram1622_right := by decide +kernel

theorem box27686_27_gram1623_run : box27686_27_gram1622_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1622_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1622_left

def box27686_27_gram1623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1622_left 0 0 1 7 (-50603006150099) false).map Grid.toRows)
def box27686_27_gram1623_left : Option (Grid 12) := box27686_27_gram1623_leftRows.map Grid.ofRows
theorem box27686_27_gram1623_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1622_left 0 0 1 7 (-50603006150099) false = box27686_27_gram1623_left := by decide +kernel

def box27686_27_gram1623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1622_left 0 0 1 7 (-50603006150099) true).map Grid.toRows)
def box27686_27_gram1623_right : Option (Grid 12) := box27686_27_gram1623_rightRows.map Grid.ofRows
theorem box27686_27_gram1623_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1622_left 0 0 1 7 (-50603006150099) true = box27686_27_gram1623_right := by decide +kernel

theorem box27686_27_gram1629_run : box27686_27_gram1623_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1623_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1623_right

def box27686_27_gram1629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1623_right 0 0 3 7 (102968586979595) false).map Grid.toRows)
def box27686_27_gram1629_left : Option (Grid 12) := box27686_27_gram1629_leftRows.map Grid.ofRows
theorem box27686_27_gram1629_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1623_right 0 0 3 7 (102968586979595) false = box27686_27_gram1629_left := by decide +kernel

def box27686_27_gram1629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1623_right 0 0 3 7 (102968586979595) true).map Grid.toRows)
def box27686_27_gram1629_right : Option (Grid 12) := box27686_27_gram1629_rightRows.map Grid.ofRows
theorem box27686_27_gram1629_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1623_right 0 0 3 7 (102968586979595) true = box27686_27_gram1629_right := by decide +kernel

def box27686_27_gram1630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1629_left.bind (run row27686Orientation.signs 3 0x927332707031))).map Grid.toRows)
def box27686_27_gram1630_run0 : Option (Grid 12) := box27686_27_gram1630_run0Rows.map Grid.ofRows
theorem box27686_27_gram1630_run0_eq : (box27686_27_gram1629_left.bind (run row27686Orientation.signs 3 0x927332707031)) = box27686_27_gram1630_run0 := by decide +kernel

theorem box27686_27_gram1630_run : box27686_27_gram1629_left.bind (run row27686Orientation.signs 3 0x927332707031) = box27686_27_gram1630_run0 :=
  box27686_27_gram1630_run0_eq

def box27686_27_gram1630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1630_run0 0 0 1 10 (84708178831131) false).map Grid.toRows)
def box27686_27_gram1630_left : Option (Grid 12) := box27686_27_gram1630_leftRows.map Grid.ofRows
theorem box27686_27_gram1630_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1630_run0 0 0 1 10 (84708178831131) false = box27686_27_gram1630_left := by decide +kernel

def box27686_27_gram1630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1630_run0 0 0 1 10 (84708178831131) true).map Grid.toRows)
def box27686_27_gram1630_right : Option (Grid 12) := box27686_27_gram1630_rightRows.map Grid.ofRows
theorem box27686_27_gram1630_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1630_run0 0 0 1 10 (84708178831131) true = box27686_27_gram1630_right := by decide +kernel

def box27686_27_gram1659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1629_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_27_gram1659_run0 : Option (Grid 12) := box27686_27_gram1659_run0Rows.map Grid.ofRows
theorem box27686_27_gram1659_run0_eq : (box27686_27_gram1629_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_27_gram1659_run0 := by decide +kernel

theorem box27686_27_gram1659_run : box27686_27_gram1629_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_27_gram1659_run0 :=
  box27686_27_gram1659_run0_eq

def box27686_27_gram1659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1659_run0 0 0 1 10 (84708178831131) false).map Grid.toRows)
def box27686_27_gram1659_left : Option (Grid 12) := box27686_27_gram1659_leftRows.map Grid.ofRows
theorem box27686_27_gram1659_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1659_run0 0 0 1 10 (84708178831131) false = box27686_27_gram1659_left := by decide +kernel

def box27686_27_gram1659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1659_run0 0 0 1 10 (84708178831131) true).map Grid.toRows)
def box27686_27_gram1659_right : Option (Grid 12) := box27686_27_gram1659_rightRows.map Grid.ofRows
theorem box27686_27_gram1659_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1659_run0 0 0 1 10 (84708178831131) true = box27686_27_gram1659_right := by decide +kernel

def box27686_27_gram1673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1659_right.bind (run row27686Orientation.signs 2 0x9273a273))).map Grid.toRows)
def box27686_27_gram1673_run0 : Option (Grid 12) := box27686_27_gram1673_run0Rows.map Grid.ofRows
theorem box27686_27_gram1673_run0_eq : (box27686_27_gram1659_right.bind (run row27686Orientation.signs 2 0x9273a273)) = box27686_27_gram1673_run0 := by decide +kernel

theorem box27686_27_gram1673_run : box27686_27_gram1659_right.bind (run row27686Orientation.signs 2 0x9273a273) = box27686_27_gram1673_run0 :=
  box27686_27_gram1673_run0_eq

def box27686_27_gram1673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1673_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
def box27686_27_gram1673_left : Option (Grid 12) := box27686_27_gram1673_leftRows.map Grid.ofRows
theorem box27686_27_gram1673_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1673_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram1673_left := by decide +kernel

def box27686_27_gram1673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1673_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
def box27686_27_gram1673_right : Option (Grid 12) := box27686_27_gram1673_rightRows.map Grid.ofRows
theorem box27686_27_gram1673_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1673_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram1673_right := by decide +kernel

theorem box27686_27_gram1698_run : box27686_27_gram1622_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1622_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1622_right

def box27686_27_gram1698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1622_right 0 0 1 7 (-50603006150099) false).map Grid.toRows)
def box27686_27_gram1698_left : Option (Grid 12) := box27686_27_gram1698_leftRows.map Grid.ofRows
theorem box27686_27_gram1698_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1622_right 0 0 1 7 (-50603006150099) false = box27686_27_gram1698_left := by decide +kernel

def box27686_27_gram1698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1622_right 0 0 1 7 (-50603006150099) true).map Grid.toRows)
def box27686_27_gram1698_right : Option (Grid 12) := box27686_27_gram1698_rightRows.map Grid.ofRows
theorem box27686_27_gram1698_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1622_right 0 0 1 7 (-50603006150099) true = box27686_27_gram1698_right := by decide +kernel

def box27686_27_gram1699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1698_left.bind (run row27686Orientation.signs 5 0x92303210213075a13271))).map Grid.toRows)
def box27686_27_gram1699_run0 : Option (Grid 12) := box27686_27_gram1699_run0Rows.map Grid.ofRows
theorem box27686_27_gram1699_run0_eq : (box27686_27_gram1698_left.bind (run row27686Orientation.signs 5 0x92303210213075a13271)) = box27686_27_gram1699_run0 := by decide +kernel

theorem box27686_27_gram1699_run : box27686_27_gram1698_left.bind (run row27686Orientation.signs 5 0x92303210213075a13271) = box27686_27_gram1699_run0 :=
  box27686_27_gram1699_run0_eq

def box27686_27_gram1699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1699_run0 0 0 3 7 (102968586979595) false).map Grid.toRows)
def box27686_27_gram1699_left : Option (Grid 12) := box27686_27_gram1699_leftRows.map Grid.ofRows
theorem box27686_27_gram1699_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1699_run0 0 0 3 7 (102968586979595) false = box27686_27_gram1699_left := by decide +kernel

def box27686_27_gram1699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1699_run0 0 0 3 7 (102968586979595) true).map Grid.toRows)
def box27686_27_gram1699_right : Option (Grid 12) := box27686_27_gram1699_rightRows.map Grid.ofRows
theorem box27686_27_gram1699_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1699_run0 0 0 3 7 (102968586979595) true = box27686_27_gram1699_right := by decide +kernel

theorem box27686_27_gram1728_run : box27686_27_gram1698_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1698_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1698_right

def box27686_27_gram1728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1698_right 0 0 3 7 (102968586979595) false).map Grid.toRows)
def box27686_27_gram1728_left : Option (Grid 12) := box27686_27_gram1728_leftRows.map Grid.ofRows
theorem box27686_27_gram1728_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1698_right 0 0 3 7 (102968586979595) false = box27686_27_gram1728_left := by decide +kernel

def box27686_27_gram1728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1698_right 0 0 3 7 (102968586979595) true).map Grid.toRows)
def box27686_27_gram1728_right : Option (Grid 12) := box27686_27_gram1728_rightRows.map Grid.ofRows
theorem box27686_27_gram1728_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1698_right 0 0 3 7 (102968586979595) true = box27686_27_gram1728_right := by decide +kernel

theorem box27686_27_gram1729_run : box27686_27_gram1728_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1728_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1728_left

def box27686_27_gram1729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1728_left 0 0 1 10 (107299416468302) false).map Grid.toRows)
def box27686_27_gram1729_left : Option (Grid 12) := box27686_27_gram1729_leftRows.map Grid.ofRows
theorem box27686_27_gram1729_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1728_left 0 0 1 10 (107299416468302) false = box27686_27_gram1729_left := by decide +kernel

def box27686_27_gram1729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1728_left 0 0 1 10 (107299416468302) true).map Grid.toRows)
def box27686_27_gram1729_right : Option (Grid 12) := box27686_27_gram1729_rightRows.map Grid.ofRows
theorem box27686_27_gram1729_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1728_left 0 0 1 10 (107299416468302) true = box27686_27_gram1729_right := by decide +kernel

theorem box27686_27_gram1795_run : box27686_27_gram975_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram975_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram975_right

def box27686_27_gram1795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram975_right 0 0 1 7 (-117721770385782) false).map Grid.toRows)
def box27686_27_gram1795_left : Option (Grid 12) := box27686_27_gram1795_leftRows.map Grid.ofRows
theorem box27686_27_gram1795_left_eq : splitChild? row27686Orientation.signs box27686_27_gram975_right 0 0 1 7 (-117721770385782) false = box27686_27_gram1795_left := by decide +kernel

def box27686_27_gram1795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram975_right 0 0 1 7 (-117721770385782) true).map Grid.toRows)
def box27686_27_gram1795_right : Option (Grid 12) := box27686_27_gram1795_rightRows.map Grid.ofRows
theorem box27686_27_gram1795_right_eq : splitChild? row27686Orientation.signs box27686_27_gram975_right 0 0 1 7 (-117721770385782) true = box27686_27_gram1795_right := by decide +kernel

theorem box27686_27_gram1819_run : box27686_27_gram1795_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1795_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1795_right

def box27686_27_gram1819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1795_right 0 0 3 7 (67638120694270) false).map Grid.toRows)
def box27686_27_gram1819_left : Option (Grid 12) := box27686_27_gram1819_leftRows.map Grid.ofRows
theorem box27686_27_gram1819_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1795_right 0 0 3 7 (67638120694270) false = box27686_27_gram1819_left := by decide +kernel

def box27686_27_gram1819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1795_right 0 0 3 7 (67638120694270) true).map Grid.toRows)
def box27686_27_gram1819_right : Option (Grid 12) := box27686_27_gram1819_rightRows.map Grid.ofRows
theorem box27686_27_gram1819_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1795_right 0 0 3 7 (67638120694270) true = box27686_27_gram1819_right := by decide +kernel

theorem box27686_27_gram1820_run : box27686_27_gram1819_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1819_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1819_left

def box27686_27_gram1820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1819_left 0 0 1 10 (163777510561230) false).map Grid.toRows)
def box27686_27_gram1820_left : Option (Grid 12) := box27686_27_gram1820_leftRows.map Grid.ofRows
theorem box27686_27_gram1820_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1819_left 0 0 1 10 (163777510561230) false = box27686_27_gram1820_left := by decide +kernel

def box27686_27_gram1820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1819_left 0 0 1 10 (163777510561230) true).map Grid.toRows)
def box27686_27_gram1820_right : Option (Grid 12) := box27686_27_gram1820_rightRows.map Grid.ofRows
theorem box27686_27_gram1820_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1819_left 0 0 1 10 (163777510561230) true = box27686_27_gram1820_right := by decide +kernel

theorem box27686_27_gram1821_run : box27686_27_gram1820_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1820_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1820_left

def box27686_27_gram1821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1820_left 0 0 1 7 (-72975927561993) false).map Grid.toRows)
def box27686_27_gram1821_left : Option (Grid 12) := box27686_27_gram1821_leftRows.map Grid.ofRows
theorem box27686_27_gram1821_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1820_left 0 0 1 7 (-72975927561993) false = box27686_27_gram1821_left := by decide +kernel

def box27686_27_gram1821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1820_left 0 0 1 7 (-72975927561993) true).map Grid.toRows)
def box27686_27_gram1821_right : Option (Grid 12) := box27686_27_gram1821_rightRows.map Grid.ofRows
theorem box27686_27_gram1821_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1820_left 0 0 1 7 (-72975927561993) true = box27686_27_gram1821_right := by decide +kernel

theorem box27686_27_gram1822_run : box27686_27_gram1821_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1821_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1821_left

def box27686_27_gram1822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1821_left 0 0 3 7 (44084476504053) false).map Grid.toRows)
def box27686_27_gram1822_left : Option (Grid 12) := box27686_27_gram1822_leftRows.map Grid.ofRows
theorem box27686_27_gram1822_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1821_left 0 0 3 7 (44084476504053) false = box27686_27_gram1822_left := by decide +kernel

def box27686_27_gram1822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1821_left 0 0 3 7 (44084476504053) true).map Grid.toRows)
def box27686_27_gram1822_right : Option (Grid 12) := box27686_27_gram1822_rightRows.map Grid.ofRows
theorem box27686_27_gram1822_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1821_left 0 0 3 7 (44084476504053) true = box27686_27_gram1822_right := by decide +kernel

theorem box27686_27_gram1823_run : box27686_27_gram1822_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1822_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1822_left

def box27686_27_gram1823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1822_left 0 0 1 10 (141186272924059) false).map Grid.toRows)
def box27686_27_gram1823_left : Option (Grid 12) := box27686_27_gram1823_leftRows.map Grid.ofRows
theorem box27686_27_gram1823_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1822_left 0 0 1 10 (141186272924059) false = box27686_27_gram1823_left := by decide +kernel

def box27686_27_gram1823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1822_left 0 0 1 10 (141186272924059) true).map Grid.toRows)
def box27686_27_gram1823_right : Option (Grid 12) := box27686_27_gram1823_rightRows.map Grid.ofRows
theorem box27686_27_gram1823_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1822_left 0 0 1 10 (141186272924059) true = box27686_27_gram1823_right := by decide +kernel

def box27686_27_gram1824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1823_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471))).map Grid.toRows)
def box27686_27_gram1824_run0 : Option (Grid 12) := box27686_27_gram1824_run0Rows.map Grid.ofRows
theorem box27686_27_gram1824_run0_eq : (box27686_27_gram1823_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471)) = box27686_27_gram1824_run0 := by decide +kernel

theorem box27686_27_gram1824_run : box27686_27_gram1823_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471) = box27686_27_gram1824_run0 :=
  box27686_27_gram1824_run0_eq

def box27686_27_gram1824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1824_run0 0 0 1 7 (-95348848973888) false).map Grid.toRows)
def box27686_27_gram1824_left : Option (Grid 12) := box27686_27_gram1824_leftRows.map Grid.ofRows
theorem box27686_27_gram1824_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1824_run0 0 0 1 7 (-95348848973888) false = box27686_27_gram1824_left := by decide +kernel

def box27686_27_gram1824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1824_run0 0 0 1 7 (-95348848973888) true).map Grid.toRows)
def box27686_27_gram1824_right : Option (Grid 12) := box27686_27_gram1824_rightRows.map Grid.ofRows
theorem box27686_27_gram1824_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1824_run0 0 0 1 7 (-95348848973888) true = box27686_27_gram1824_right := by decide +kernel

def box27686_27_gram1836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1824_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_27_gram1836_run0 : Option (Grid 12) := box27686_27_gram1836_run0Rows.map Grid.ofRows
theorem box27686_27_gram1836_run0_eq : (box27686_27_gram1824_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_27_gram1836_run0 := by decide +kernel

theorem box27686_27_gram1836_run : box27686_27_gram1824_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_27_gram1836_run0 :=
  box27686_27_gram1836_run0_eq

def box27686_27_gram1836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1836_run0 0 0 3 7 (32307654408944) false).map Grid.toRows)
def box27686_27_gram1836_left : Option (Grid 12) := box27686_27_gram1836_leftRows.map Grid.ofRows
theorem box27686_27_gram1836_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1836_run0 0 0 3 7 (32307654408944) false = box27686_27_gram1836_left := by decide +kernel

def box27686_27_gram1836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1836_run0 0 0 3 7 (32307654408944) true).map Grid.toRows)
def box27686_27_gram1836_right : Option (Grid 12) := box27686_27_gram1836_rightRows.map Grid.ofRows
theorem box27686_27_gram1836_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1836_run0 0 0 3 7 (32307654408944) true = box27686_27_gram1836_right := by decide +kernel

def box27686_27_gram1863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1823_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
def box27686_27_gram1863_run0 : Option (Grid 12) := box27686_27_gram1863_run0Rows.map Grid.ofRows
theorem box27686_27_gram1863_run0_eq : (box27686_27_gram1823_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_27_gram1863_run0 := by decide +kernel

theorem box27686_27_gram1863_run : box27686_27_gram1823_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_27_gram1863_run0 :=
  box27686_27_gram1863_run0_eq

def box27686_27_gram1863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1863_run0 0 0 1 7 (-95348848973888) false).map Grid.toRows)
def box27686_27_gram1863_left : Option (Grid 12) := box27686_27_gram1863_leftRows.map Grid.ofRows
theorem box27686_27_gram1863_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1863_run0 0 0 1 7 (-95348848973888) false = box27686_27_gram1863_left := by decide +kernel

def box27686_27_gram1863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1863_run0 0 0 1 7 (-95348848973888) true).map Grid.toRows)
def box27686_27_gram1863_right : Option (Grid 12) := box27686_27_gram1863_rightRows.map Grid.ofRows
theorem box27686_27_gram1863_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1863_run0 0 0 1 7 (-95348848973888) true = box27686_27_gram1863_right := by decide +kernel

def box27686_27_gram1864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1863_left.bind (run row27686Orientation.signs 12 0x98a397a3a940a073a051a9419541a3415073a47143717031))).map Grid.toRows)
def box27686_27_gram1864_run0 : Option (Grid 12) := box27686_27_gram1864_run0Rows.map Grid.ofRows
theorem box27686_27_gram1864_run0_eq : (box27686_27_gram1863_left.bind (run row27686Orientation.signs 12 0x98a397a3a940a073a051a9419541a3415073a47143717031)) = box27686_27_gram1864_run0 := by decide +kernel

theorem box27686_27_gram1864_run : box27686_27_gram1863_left.bind (run row27686Orientation.signs 12 0x98a397a3a940a073a051a9419541a3415073a47143717031) = box27686_27_gram1864_run0 :=
  box27686_27_gram1864_run0_eq

def box27686_27_gram1864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1864_run0 0 0 3 7 (32307654408944) false).map Grid.toRows)
def box27686_27_gram1864_left : Option (Grid 12) := box27686_27_gram1864_leftRows.map Grid.ofRows
theorem box27686_27_gram1864_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1864_run0 0 0 3 7 (32307654408944) false = box27686_27_gram1864_left := by decide +kernel

def box27686_27_gram1864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1864_run0 0 0 3 7 (32307654408944) true).map Grid.toRows)
def box27686_27_gram1864_right : Option (Grid 12) := box27686_27_gram1864_rightRows.map Grid.ofRows
theorem box27686_27_gram1864_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1864_run0 0 0 3 7 (32307654408944) true = box27686_27_gram1864_right := by decide +kernel

def box27686_27_gram1893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1863_right.bind (run row27686Orientation.signs 4 0x9230954132707031))).map Grid.toRows)
def box27686_27_gram1893_run0 : Option (Grid 12) := box27686_27_gram1893_run0Rows.map Grid.ofRows
theorem box27686_27_gram1893_run0_eq : (box27686_27_gram1863_right.bind (run row27686Orientation.signs 4 0x9230954132707031)) = box27686_27_gram1893_run0 := by decide +kernel

theorem box27686_27_gram1893_run : box27686_27_gram1863_right.bind (run row27686Orientation.signs 4 0x9230954132707031) = box27686_27_gram1893_run0 :=
  box27686_27_gram1893_run0_eq

def box27686_27_gram1893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1893_run0 0 0 3 7 (32307654408944) false).map Grid.toRows)
def box27686_27_gram1893_left : Option (Grid 12) := box27686_27_gram1893_leftRows.map Grid.ofRows
theorem box27686_27_gram1893_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1893_run0 0 0 3 7 (32307654408944) false = box27686_27_gram1893_left := by decide +kernel

def box27686_27_gram1893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1893_run0 0 0 3 7 (32307654408944) true).map Grid.toRows)
def box27686_27_gram1893_right : Option (Grid 12) := box27686_27_gram1893_rightRows.map Grid.ofRows
theorem box27686_27_gram1893_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1893_run0 0 0 3 7 (32307654408944) true = box27686_27_gram1893_right := by decide +kernel

theorem box27686_27_gram1928_run : box27686_27_gram1822_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1822_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1822_right

def box27686_27_gram1928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1822_right 0 0 1 10 (141186272924059) false).map Grid.toRows)
def box27686_27_gram1928_left : Option (Grid 12) := box27686_27_gram1928_leftRows.map Grid.ofRows
theorem box27686_27_gram1928_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1822_right 0 0 1 10 (141186272924059) false = box27686_27_gram1928_left := by decide +kernel

def box27686_27_gram1928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1822_right 0 0 1 10 (141186272924059) true).map Grid.toRows)
def box27686_27_gram1928_right : Option (Grid 12) := box27686_27_gram1928_rightRows.map Grid.ofRows
theorem box27686_27_gram1928_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1822_right 0 0 1 10 (141186272924059) true = box27686_27_gram1928_right := by decide +kernel

def box27686_27_gram1929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1928_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
def box27686_27_gram1929_run0 : Option (Grid 12) := box27686_27_gram1929_run0Rows.map Grid.ofRows
theorem box27686_27_gram1929_run0_eq : (box27686_27_gram1928_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_27_gram1929_run0 := by decide +kernel

theorem box27686_27_gram1929_run : box27686_27_gram1928_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_27_gram1929_run0 :=
  box27686_27_gram1929_run0_eq

def box27686_27_gram1929_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1929_run0 0 0 1 7 (-95348848973888) false).map Grid.toRows)
def box27686_27_gram1929_left : Option (Grid 12) := box27686_27_gram1929_leftRows.map Grid.ofRows
theorem box27686_27_gram1929_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1929_run0 0 0 1 7 (-95348848973888) false = box27686_27_gram1929_left := by decide +kernel

def box27686_27_gram1929_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1929_run0 0 0 1 7 (-95348848973888) true).map Grid.toRows)
def box27686_27_gram1929_right : Option (Grid 12) := box27686_27_gram1929_rightRows.map Grid.ofRows
theorem box27686_27_gram1929_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1929_run0 0 0 1 7 (-95348848973888) true = box27686_27_gram1929_right := by decide +kernel

def box27686_27_gram1941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1929_right.bind (run row27686Orientation.signs 3 0xa941954175a1))).map Grid.toRows)
def box27686_27_gram1941_run0 : Option (Grid 12) := box27686_27_gram1941_run0Rows.map Grid.ofRows
theorem box27686_27_gram1941_run0_eq : (box27686_27_gram1929_right.bind (run row27686Orientation.signs 3 0xa941954175a1)) = box27686_27_gram1941_run0 := by decide +kernel

theorem box27686_27_gram1941_run : box27686_27_gram1929_right.bind (run row27686Orientation.signs 3 0xa941954175a1) = box27686_27_gram1941_run0 :=
  box27686_27_gram1941_run0_eq

def box27686_27_gram1941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1941_run0 0 0 3 7 (55861298599161) false).map Grid.toRows)
def box27686_27_gram1941_left : Option (Grid 12) := box27686_27_gram1941_leftRows.map Grid.ofRows
theorem box27686_27_gram1941_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1941_run0 0 0 3 7 (55861298599161) false = box27686_27_gram1941_left := by decide +kernel

def box27686_27_gram1941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1941_run0 0 0 3 7 (55861298599161) true).map Grid.toRows)
def box27686_27_gram1941_right : Option (Grid 12) := box27686_27_gram1941_rightRows.map Grid.ofRows
theorem box27686_27_gram1941_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1941_run0 0 0 3 7 (55861298599161) true = box27686_27_gram1941_right := by decide +kernel

theorem box27686_27_gram1970_run : box27686_27_gram1928_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1928_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1928_right

def box27686_27_gram1970_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1928_right 0 0 1 7 (-95348848973888) false).map Grid.toRows)
def box27686_27_gram1970_left : Option (Grid 12) := box27686_27_gram1970_leftRows.map Grid.ofRows
theorem box27686_27_gram1970_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1928_right 0 0 1 7 (-95348848973888) false = box27686_27_gram1970_left := by decide +kernel

def box27686_27_gram1970_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1928_right 0 0 1 7 (-95348848973888) true).map Grid.toRows)
def box27686_27_gram1970_right : Option (Grid 12) := box27686_27_gram1970_rightRows.map Grid.ofRows
theorem box27686_27_gram1970_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1928_right 0 0 1 7 (-95348848973888) true = box27686_27_gram1970_right := by decide +kernel

def box27686_27_gram1982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1970_right.bind (run row27686Orientation.signs 1 0x9731))).map Grid.toRows)
def box27686_27_gram1982_run0 : Option (Grid 12) := box27686_27_gram1982_run0Rows.map Grid.ofRows
theorem box27686_27_gram1982_run0_eq : (box27686_27_gram1970_right.bind (run row27686Orientation.signs 1 0x9731)) = box27686_27_gram1982_run0 := by decide +kernel

theorem box27686_27_gram1982_run : box27686_27_gram1970_right.bind (run row27686Orientation.signs 1 0x9731) = box27686_27_gram1982_run0 :=
  box27686_27_gram1982_run0_eq

def box27686_27_gram1982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1982_run0 0 0 3 7 (55861298599161) false).map Grid.toRows)
def box27686_27_gram1982_left : Option (Grid 12) := box27686_27_gram1982_leftRows.map Grid.ofRows
theorem box27686_27_gram1982_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1982_run0 0 0 3 7 (55861298599161) false = box27686_27_gram1982_left := by decide +kernel

def box27686_27_gram1982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1982_run0 0 0 3 7 (55861298599161) true).map Grid.toRows)
def box27686_27_gram1982_right : Option (Grid 12) := box27686_27_gram1982_rightRows.map Grid.ofRows
theorem box27686_27_gram1982_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1982_run0 0 0 3 7 (55861298599161) true = box27686_27_gram1982_right := by decide +kernel

theorem box27686_27_gram2017_run : box27686_27_gram1821_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1821_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1821_right

def box27686_27_gram2017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1821_right 0 0 3 7 (44084476504053) false).map Grid.toRows)
def box27686_27_gram2017_left : Option (Grid 12) := box27686_27_gram2017_leftRows.map Grid.ofRows
theorem box27686_27_gram2017_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1821_right 0 0 3 7 (44084476504053) false = box27686_27_gram2017_left := by decide +kernel

def box27686_27_gram2017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1821_right 0 0 3 7 (44084476504053) true).map Grid.toRows)
def box27686_27_gram2017_right : Option (Grid 12) := box27686_27_gram2017_rightRows.map Grid.ofRows
theorem box27686_27_gram2017_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1821_right 0 0 3 7 (44084476504053) true = box27686_27_gram2017_right := by decide +kernel

def box27686_27_gram2018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2017_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_27_gram2018_run0 : Option (Grid 12) := box27686_27_gram2018_run0Rows.map Grid.ofRows
theorem box27686_27_gram2018_run0_eq : (box27686_27_gram2017_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_27_gram2018_run0 := by decide +kernel

theorem box27686_27_gram2018_run : box27686_27_gram2017_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_27_gram2018_run0 :=
  box27686_27_gram2018_run0_eq

def box27686_27_gram2018_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2018_run0 0 0 1 10 (141186272924059) false).map Grid.toRows)
def box27686_27_gram2018_left : Option (Grid 12) := box27686_27_gram2018_leftRows.map Grid.ofRows
theorem box27686_27_gram2018_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2018_run0 0 0 1 10 (141186272924059) false = box27686_27_gram2018_left := by decide +kernel

def box27686_27_gram2018_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2018_run0 0 0 1 10 (141186272924059) true).map Grid.toRows)
def box27686_27_gram2018_right : Option (Grid 12) := box27686_27_gram2018_rightRows.map Grid.ofRows
theorem box27686_27_gram2018_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2018_run0 0 0 1 10 (141186272924059) true = box27686_27_gram2018_right := by decide +kernel

theorem box27686_27_gram2019_run : box27686_27_gram2018_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2018_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2018_left

def box27686_27_gram2019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2018_left 0 0 1 7 (-50603006150099) false).map Grid.toRows)
def box27686_27_gram2019_left : Option (Grid 12) := box27686_27_gram2019_leftRows.map Grid.ofRows
theorem box27686_27_gram2019_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2018_left 0 0 1 7 (-50603006150099) false = box27686_27_gram2019_left := by decide +kernel

def box27686_27_gram2019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2018_left 0 0 1 7 (-50603006150099) true).map Grid.toRows)
def box27686_27_gram2019_right : Option (Grid 12) := box27686_27_gram2019_rightRows.map Grid.ofRows
theorem box27686_27_gram2019_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2018_left 0 0 1 7 (-50603006150099) true = box27686_27_gram2019_right := by decide +kernel

def box27686_27_gram2020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2019_left.bind (run row27686Orientation.signs 4 0xa94143a7a471a371))).map Grid.toRows)
def box27686_27_gram2020_run0 : Option (Grid 12) := box27686_27_gram2020_run0Rows.map Grid.ofRows
theorem box27686_27_gram2020_run0_eq : (box27686_27_gram2019_left.bind (run row27686Orientation.signs 4 0xa94143a7a471a371)) = box27686_27_gram2020_run0 := by decide +kernel

theorem box27686_27_gram2020_run : box27686_27_gram2019_left.bind (run row27686Orientation.signs 4 0xa94143a7a471a371) = box27686_27_gram2020_run0 :=
  box27686_27_gram2020_run0_eq

def box27686_27_gram2020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2020_run0 0 0 3 7 (32307654408944) false).map Grid.toRows)
def box27686_27_gram2020_left : Option (Grid 12) := box27686_27_gram2020_leftRows.map Grid.ofRows
theorem box27686_27_gram2020_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2020_run0 0 0 3 7 (32307654408944) false = box27686_27_gram2020_left := by decide +kernel

def box27686_27_gram2020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2020_run0 0 0 3 7 (32307654408944) true).map Grid.toRows)
def box27686_27_gram2020_right : Option (Grid 12) := box27686_27_gram2020_rightRows.map Grid.ofRows
theorem box27686_27_gram2020_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2020_run0 0 0 3 7 (32307654408944) true = box27686_27_gram2020_right := by decide +kernel

def box27686_27_gram2021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2020_left.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
def box27686_27_gram2021_run0 : Option (Grid 12) := box27686_27_gram2021_run0Rows.map Grid.ofRows
theorem box27686_27_gram2021_run0_eq : (box27686_27_gram2020_left.bind (run row27686Orientation.signs 1 0x9230)) = box27686_27_gram2021_run0 := by decide +kernel

theorem box27686_27_gram2021_run : box27686_27_gram2020_left.bind (run row27686Orientation.signs 1 0x9230) = box27686_27_gram2021_run0 :=
  box27686_27_gram2021_run0_eq

def box27686_27_gram2021_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2021_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
def box27686_27_gram2021_left : Option (Grid 12) := box27686_27_gram2021_leftRows.map Grid.ofRows
theorem box27686_27_gram2021_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2021_run0 0 0 1 10 (129890654105473) false = box27686_27_gram2021_left := by decide +kernel

def box27686_27_gram2021_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2021_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
def box27686_27_gram2021_right : Option (Grid 12) := box27686_27_gram2021_rightRows.map Grid.ofRows
theorem box27686_27_gram2021_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2021_run0 0 0 1 10 (129890654105473) true = box27686_27_gram2021_right := by decide +kernel

def box27686_27_gram2065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2019_right.bind (run row27686Orientation.signs 10 0x63723210217392302130321021735371213075a1))).map Grid.toRows)
def box27686_27_gram2065_run0 : Option (Grid 12) := box27686_27_gram2065_run0Rows.map Grid.ofRows
theorem box27686_27_gram2065_run0_eq : (box27686_27_gram2019_right.bind (run row27686Orientation.signs 10 0x63723210217392302130321021735371213075a1)) = box27686_27_gram2065_run0 := by decide +kernel

theorem box27686_27_gram2065_run : box27686_27_gram2019_right.bind (run row27686Orientation.signs 10 0x63723210217392302130321021735371213075a1) = box27686_27_gram2065_run0 :=
  box27686_27_gram2065_run0_eq

def box27686_27_gram2065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2065_run0 0 0 3 7 (32307654408944) false).map Grid.toRows)
def box27686_27_gram2065_left : Option (Grid 12) := box27686_27_gram2065_leftRows.map Grid.ofRows
theorem box27686_27_gram2065_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2065_run0 0 0 3 7 (32307654408944) false = box27686_27_gram2065_left := by decide +kernel

def box27686_27_gram2065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2065_run0 0 0 3 7 (32307654408944) true).map Grid.toRows)
def box27686_27_gram2065_right : Option (Grid 12) := box27686_27_gram2065_rightRows.map Grid.ofRows
theorem box27686_27_gram2065_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2065_run0 0 0 3 7 (32307654408944) true = box27686_27_gram2065_right := by decide +kernel

def box27686_27_gram2089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2065_right.bind (run row27686Orientation.signs 20 0x3210217376532130321021303210217332102173a653635221303210527321732130321021732130))).map Grid.toRows)
def box27686_27_gram2089_run0 : Option (Grid 12) := box27686_27_gram2089_run0Rows.map Grid.ofRows
theorem box27686_27_gram2089_run0_eq : (box27686_27_gram2065_right.bind (run row27686Orientation.signs 20 0x3210217376532130321021303210217332102173a653635221303210527321732130321021732130)) = box27686_27_gram2089_run0 := by decide +kernel

theorem box27686_27_gram2089_run : box27686_27_gram2065_right.bind (run row27686Orientation.signs 20 0x3210217376532130321021303210217332102173a653635221303210527321732130321021732130) = box27686_27_gram2089_run0 :=
  box27686_27_gram2089_run0_eq

def box27686_27_gram2089_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2089_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
def box27686_27_gram2089_left : Option (Grid 12) := box27686_27_gram2089_leftRows.map Grid.ofRows
theorem box27686_27_gram2089_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2089_run0 0 0 1 10 (129890654105473) false = box27686_27_gram2089_left := by decide +kernel

def box27686_27_gram2089_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2089_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
def box27686_27_gram2089_right : Option (Grid 12) := box27686_27_gram2089_rightRows.map Grid.ofRows
theorem box27686_27_gram2089_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2089_run0 0 0 1 10 (129890654105473) true = box27686_27_gram2089_right := by decide +kernel

theorem box27686_27_gram2122_run : box27686_27_gram2018_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2018_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2018_right

def box27686_27_gram2122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2018_right 0 0 1 7 (-50603006150099) false).map Grid.toRows)
def box27686_27_gram2122_left : Option (Grid 12) := box27686_27_gram2122_leftRows.map Grid.ofRows
theorem box27686_27_gram2122_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2018_right 0 0 1 7 (-50603006150099) false = box27686_27_gram2122_left := by decide +kernel

def box27686_27_gram2122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2018_right 0 0 1 7 (-50603006150099) true).map Grid.toRows)
def box27686_27_gram2122_right : Option (Grid 12) := box27686_27_gram2122_rightRows.map Grid.ofRows
theorem box27686_27_gram2122_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2018_right 0 0 1 7 (-50603006150099) true = box27686_27_gram2122_right := by decide +kernel

def box27686_27_gram2123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2122_left.bind (run row27686Orientation.signs 4 0x92309541a9315471))).map Grid.toRows)
def box27686_27_gram2123_run0 : Option (Grid 12) := box27686_27_gram2123_run0Rows.map Grid.ofRows
theorem box27686_27_gram2123_run0_eq : (box27686_27_gram2122_left.bind (run row27686Orientation.signs 4 0x92309541a9315471)) = box27686_27_gram2123_run0 := by decide +kernel

theorem box27686_27_gram2123_run : box27686_27_gram2122_left.bind (run row27686Orientation.signs 4 0x92309541a9315471) = box27686_27_gram2123_run0 :=
  box27686_27_gram2123_run0_eq

def box27686_27_gram2123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2123_run0 0 0 3 7 (32307654408944) false).map Grid.toRows)
def box27686_27_gram2123_left : Option (Grid 12) := box27686_27_gram2123_leftRows.map Grid.ofRows
theorem box27686_27_gram2123_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2123_run0 0 0 3 7 (32307654408944) false = box27686_27_gram2123_left := by decide +kernel

def box27686_27_gram2123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2123_run0 0 0 3 7 (32307654408944) true).map Grid.toRows)
def box27686_27_gram2123_right : Option (Grid 12) := box27686_27_gram2123_rightRows.map Grid.ofRows
theorem box27686_27_gram2123_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2123_run0 0 0 3 7 (32307654408944) true = box27686_27_gram2123_right := by decide +kernel

theorem box27686_27_gram2163_run : box27686_27_gram2017_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2017_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2017_right

def box27686_27_gram2163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2017_right 0 0 1 10 (141186272924059) false).map Grid.toRows)
def box27686_27_gram2163_left : Option (Grid 12) := box27686_27_gram2163_leftRows.map Grid.ofRows
theorem box27686_27_gram2163_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2017_right 0 0 1 10 (141186272924059) false = box27686_27_gram2163_left := by decide +kernel

def box27686_27_gram2163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2017_right 0 0 1 10 (141186272924059) true).map Grid.toRows)
def box27686_27_gram2163_right : Option (Grid 12) := box27686_27_gram2163_rightRows.map Grid.ofRows
theorem box27686_27_gram2163_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2017_right 0 0 1 10 (141186272924059) true = box27686_27_gram2163_right := by decide +kernel

theorem box27686_27_gram2164_run : box27686_27_gram2163_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2163_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2163_left

def box27686_27_gram2164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2163_left 0 0 1 7 (-50603006150099) false).map Grid.toRows)
def box27686_27_gram2164_left : Option (Grid 12) := box27686_27_gram2164_leftRows.map Grid.ofRows
theorem box27686_27_gram2164_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2163_left 0 0 1 7 (-50603006150099) false = box27686_27_gram2164_left := by decide +kernel

def box27686_27_gram2164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2163_left 0 0 1 7 (-50603006150099) true).map Grid.toRows)
def box27686_27_gram2164_right : Option (Grid 12) := box27686_27_gram2164_rightRows.map Grid.ofRows
theorem box27686_27_gram2164_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2163_left 0 0 1 7 (-50603006150099) true = box27686_27_gram2164_right := by decide +kernel

theorem box27686_27_gram2165_run : box27686_27_gram2164_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2164_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2164_left

def box27686_27_gram2165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2164_left 0 0 3 7 (55861298599161) false).map Grid.toRows)
def box27686_27_gram2165_left : Option (Grid 12) := box27686_27_gram2165_leftRows.map Grid.ofRows
theorem box27686_27_gram2165_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2164_left 0 0 3 7 (55861298599161) false = box27686_27_gram2165_left := by decide +kernel

def box27686_27_gram2165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2164_left 0 0 3 7 (55861298599161) true).map Grid.toRows)
def box27686_27_gram2165_right : Option (Grid 12) := box27686_27_gram2165_rightRows.map Grid.ofRows
theorem box27686_27_gram2165_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2164_left 0 0 3 7 (55861298599161) true = box27686_27_gram2165_right := by decide +kernel

def box27686_27_gram2200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2164_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_27_gram2200_run0 : Option (Grid 12) := box27686_27_gram2200_run0Rows.map Grid.ofRows
theorem box27686_27_gram2200_run0_eq : (box27686_27_gram2164_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_27_gram2200_run0 := by decide +kernel

theorem box27686_27_gram2200_run : box27686_27_gram2164_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_27_gram2200_run0 :=
  box27686_27_gram2200_run0_eq

def box27686_27_gram2200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2200_run0 0 0 3 7 (55861298599161) false).map Grid.toRows)
def box27686_27_gram2200_left : Option (Grid 12) := box27686_27_gram2200_leftRows.map Grid.ofRows
theorem box27686_27_gram2200_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2200_run0 0 0 3 7 (55861298599161) false = box27686_27_gram2200_left := by decide +kernel

def box27686_27_gram2200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2200_run0 0 0 3 7 (55861298599161) true).map Grid.toRows)
def box27686_27_gram2200_right : Option (Grid 12) := box27686_27_gram2200_rightRows.map Grid.ofRows
theorem box27686_27_gram2200_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2200_run0 0 0 3 7 (55861298599161) true = box27686_27_gram2200_right := by decide +kernel

def box27686_27_gram2201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2200_left.bind (run row27686Orientation.signs 6 0x637292302130321021732130))).map Grid.toRows)
def box27686_27_gram2201_run0 : Option (Grid 12) := box27686_27_gram2201_run0Rows.map Grid.ofRows
theorem box27686_27_gram2201_run0_eq : (box27686_27_gram2200_left.bind (run row27686Orientation.signs 6 0x637292302130321021732130)) = box27686_27_gram2201_run0 := by decide +kernel

theorem box27686_27_gram2201_run : box27686_27_gram2200_left.bind (run row27686Orientation.signs 6 0x637292302130321021732130) = box27686_27_gram2201_run0 :=
  box27686_27_gram2201_run0_eq

def box27686_27_gram2201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2201_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
def box27686_27_gram2201_left : Option (Grid 12) := box27686_27_gram2201_leftRows.map Grid.ofRows
theorem box27686_27_gram2201_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2201_run0 0 0 1 10 (129890654105473) false = box27686_27_gram2201_left := by decide +kernel

def box27686_27_gram2201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2201_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
def box27686_27_gram2201_right : Option (Grid 12) := box27686_27_gram2201_rightRows.map Grid.ofRows
theorem box27686_27_gram2201_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2201_run0 0 0 1 10 (129890654105473) true = box27686_27_gram2201_right := by decide +kernel

theorem box27686_27_gram2240_run : box27686_27_gram2200_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2200_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2200_right

def box27686_27_gram2240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2200_right 0 0 1 10 (129890654105473) false).map Grid.toRows)
def box27686_27_gram2240_left : Option (Grid 12) := box27686_27_gram2240_leftRows.map Grid.ofRows
theorem box27686_27_gram2240_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2200_right 0 0 1 10 (129890654105473) false = box27686_27_gram2240_left := by decide +kernel

def box27686_27_gram2240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2200_right 0 0 1 10 (129890654105473) true).map Grid.toRows)
def box27686_27_gram2240_right : Option (Grid 12) := box27686_27_gram2240_rightRows.map Grid.ofRows
theorem box27686_27_gram2240_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2200_right 0 0 1 10 (129890654105473) true = box27686_27_gram2240_right := by decide +kernel

theorem box27686_27_gram2265_run : box27686_27_gram2163_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2163_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2163_right

def box27686_27_gram2265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2163_right 0 0 1 7 (-50603006150099) false).map Grid.toRows)
def box27686_27_gram2265_left : Option (Grid 12) := box27686_27_gram2265_leftRows.map Grid.ofRows
theorem box27686_27_gram2265_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2163_right 0 0 1 7 (-50603006150099) false = box27686_27_gram2265_left := by decide +kernel

def box27686_27_gram2265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2163_right 0 0 1 7 (-50603006150099) true).map Grid.toRows)
def box27686_27_gram2265_right : Option (Grid 12) := box27686_27_gram2265_rightRows.map Grid.ofRows
theorem box27686_27_gram2265_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2163_right 0 0 1 7 (-50603006150099) true = box27686_27_gram2265_right := by decide +kernel

def box27686_27_gram2266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2265_left.bind (run row27686Orientation.signs 2 0xa4717031))).map Grid.toRows)
def box27686_27_gram2266_run0 : Option (Grid 12) := box27686_27_gram2266_run0Rows.map Grid.ofRows
theorem box27686_27_gram2266_run0_eq : (box27686_27_gram2265_left.bind (run row27686Orientation.signs 2 0xa4717031)) = box27686_27_gram2266_run0 := by decide +kernel

theorem box27686_27_gram2266_run : box27686_27_gram2265_left.bind (run row27686Orientation.signs 2 0xa4717031) = box27686_27_gram2266_run0 :=
  box27686_27_gram2266_run0_eq

def box27686_27_gram2266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2266_run0 0 0 3 7 (55861298599161) false).map Grid.toRows)
def box27686_27_gram2266_left : Option (Grid 12) := box27686_27_gram2266_leftRows.map Grid.ofRows
theorem box27686_27_gram2266_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2266_run0 0 0 3 7 (55861298599161) false = box27686_27_gram2266_left := by decide +kernel

def box27686_27_gram2266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2266_run0 0 0 3 7 (55861298599161) true).map Grid.toRows)
def box27686_27_gram2266_right : Option (Grid 12) := box27686_27_gram2266_rightRows.map Grid.ofRows
theorem box27686_27_gram2266_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2266_run0 0 0 3 7 (55861298599161) true = box27686_27_gram2266_right := by decide +kernel

def box27686_27_gram2267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2266_left.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
def box27686_27_gram2267_run0 : Option (Grid 12) := box27686_27_gram2267_run0Rows.map Grid.ofRows
theorem box27686_27_gram2267_run0_eq : (box27686_27_gram2266_left.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_27_gram2267_run0 := by decide +kernel

theorem box27686_27_gram2267_run : box27686_27_gram2266_left.bind (run row27686Orientation.signs 2 0x92303270) = box27686_27_gram2267_run0 :=
  box27686_27_gram2267_run0_eq

def box27686_27_gram2267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2267_run0 0 0 1 10 (152481891742644) false).map Grid.toRows)
def box27686_27_gram2267_left : Option (Grid 12) := box27686_27_gram2267_leftRows.map Grid.ofRows
theorem box27686_27_gram2267_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2267_run0 0 0 1 10 (152481891742644) false = box27686_27_gram2267_left := by decide +kernel

def box27686_27_gram2267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2267_run0 0 0 1 10 (152481891742644) true).map Grid.toRows)
def box27686_27_gram2267_right : Option (Grid 12) := box27686_27_gram2267_rightRows.map Grid.ofRows
theorem box27686_27_gram2267_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2267_run0 0 0 1 10 (152481891742644) true = box27686_27_gram2267_right := by decide +kernel

def box27686_27_gram2288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2266_right.bind (run row27686Orientation.signs 4 0x923043a7a3713270))).map Grid.toRows)
def box27686_27_gram2288_run0 : Option (Grid 12) := box27686_27_gram2288_run0Rows.map Grid.ofRows
theorem box27686_27_gram2288_run0_eq : (box27686_27_gram2266_right.bind (run row27686Orientation.signs 4 0x923043a7a3713270)) = box27686_27_gram2288_run0 := by decide +kernel

theorem box27686_27_gram2288_run : box27686_27_gram2266_right.bind (run row27686Orientation.signs 4 0x923043a7a3713270) = box27686_27_gram2288_run0 :=
  box27686_27_gram2288_run0_eq

def box27686_27_gram2288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2288_run0 0 0 1 10 (152481891742644) false).map Grid.toRows)
def box27686_27_gram2288_left : Option (Grid 12) := box27686_27_gram2288_leftRows.map Grid.ofRows
theorem box27686_27_gram2288_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2288_run0 0 0 1 10 (152481891742644) false = box27686_27_gram2288_left := by decide +kernel

def box27686_27_gram2288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2288_run0 0 0 1 10 (152481891742644) true).map Grid.toRows)
def box27686_27_gram2288_right : Option (Grid 12) := box27686_27_gram2288_rightRows.map Grid.ofRows
theorem box27686_27_gram2288_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2288_run0 0 0 1 10 (152481891742644) true = box27686_27_gram2288_right := by decide +kernel

def box27686_27_gram2311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2265_right.bind (run row27686Orientation.signs 4 0x9230a03132707031))).map Grid.toRows)
def box27686_27_gram2311_run0 : Option (Grid 12) := box27686_27_gram2311_run0Rows.map Grid.ofRows
theorem box27686_27_gram2311_run0_eq : (box27686_27_gram2265_right.bind (run row27686Orientation.signs 4 0x9230a03132707031)) = box27686_27_gram2311_run0 := by decide +kernel

theorem box27686_27_gram2311_run : box27686_27_gram2265_right.bind (run row27686Orientation.signs 4 0x9230a03132707031) = box27686_27_gram2311_run0 :=
  box27686_27_gram2311_run0_eq

def box27686_27_gram2311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2311_run0 0 0 3 7 (55861298599161) false).map Grid.toRows)
def box27686_27_gram2311_left : Option (Grid 12) := box27686_27_gram2311_leftRows.map Grid.ofRows
theorem box27686_27_gram2311_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2311_run0 0 0 3 7 (55861298599161) false = box27686_27_gram2311_left := by decide +kernel

def box27686_27_gram2311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2311_run0 0 0 3 7 (55861298599161) true).map Grid.toRows)
def box27686_27_gram2311_right : Option (Grid 12) := box27686_27_gram2311_rightRows.map Grid.ofRows
theorem box27686_27_gram2311_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2311_run0 0 0 3 7 (55861298599161) true = box27686_27_gram2311_right := by decide +kernel

def box27686_27_gram2340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1820_right.bind (run row27686Orientation.signs 5 0x71a354a182a1a471a351))).map Grid.toRows)
def box27686_27_gram2340_run0 : Option (Grid 12) := box27686_27_gram2340_run0Rows.map Grid.ofRows
theorem box27686_27_gram2340_run0_eq : (box27686_27_gram1820_right.bind (run row27686Orientation.signs 5 0x71a354a182a1a471a351)) = box27686_27_gram2340_run0 := by decide +kernel

theorem box27686_27_gram2340_run : box27686_27_gram1820_right.bind (run row27686Orientation.signs 5 0x71a354a182a1a471a351) = box27686_27_gram2340_run0 :=
  box27686_27_gram2340_run0_eq

def box27686_27_gram2340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2340_run0 0 0 1 7 (-86336841083815) false).map Grid.toRows)
def box27686_27_gram2340_left : Option (Grid 12) := box27686_27_gram2340_leftRows.map Grid.ofRows
theorem box27686_27_gram2340_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2340_run0 0 0 1 7 (-86336841083815) false = box27686_27_gram2340_left := by decide +kernel

def box27686_27_gram2340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2340_run0 0 0 1 7 (-86336841083815) true).map Grid.toRows)
def box27686_27_gram2340_right : Option (Grid 12) := box27686_27_gram2340_rightRows.map Grid.ofRows
theorem box27686_27_gram2340_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2340_run0 0 0 1 7 (-86336841083815) true = box27686_27_gram2340_right := by decide +kernel

theorem box27686_27_gram2341_run : box27686_27_gram2340_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2340_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2340_left

def box27686_27_gram2341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2340_left 0 0 3 7 (44084476504053) false).map Grid.toRows)
def box27686_27_gram2341_left : Option (Grid 12) := box27686_27_gram2341_leftRows.map Grid.ofRows
theorem box27686_27_gram2341_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2340_left 0 0 3 7 (44084476504053) false = box27686_27_gram2341_left := by decide +kernel

def box27686_27_gram2341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2340_left 0 0 3 7 (44084476504053) true).map Grid.toRows)
def box27686_27_gram2341_right : Option (Grid 12) := box27686_27_gram2341_rightRows.map Grid.ofRows
theorem box27686_27_gram2341_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2340_left 0 0 3 7 (44084476504053) true = box27686_27_gram2341_right := by decide +kernel

theorem box27686_27_gram2377_run : box27686_27_gram1819_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1819_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1819_right

def box27686_27_gram2377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1819_right 0 0 1 10 (163777510561230) false).map Grid.toRows)
def box27686_27_gram2377_left : Option (Grid 12) := box27686_27_gram2377_leftRows.map Grid.ofRows
theorem box27686_27_gram2377_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1819_right 0 0 1 10 (163777510561230) false = box27686_27_gram2377_left := by decide +kernel

def box27686_27_gram2377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1819_right 0 0 1 10 (163777510561230) true).map Grid.toRows)
def box27686_27_gram2377_right : Option (Grid 12) := box27686_27_gram2377_rightRows.map Grid.ofRows
theorem box27686_27_gram2377_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1819_right 0 0 1 10 (163777510561230) true = box27686_27_gram2377_right := by decide +kernel

theorem box27686_27_gram2378_run : box27686_27_gram2377_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2377_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2377_left

def box27686_27_gram2378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2377_left 0 0 1 7 (-72975927561993) false).map Grid.toRows)
def box27686_27_gram2378_left : Option (Grid 12) := box27686_27_gram2378_leftRows.map Grid.ofRows
theorem box27686_27_gram2378_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2377_left 0 0 1 7 (-72975927561993) false = box27686_27_gram2378_left := by decide +kernel

def box27686_27_gram2378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2377_left 0 0 1 7 (-72975927561993) true).map Grid.toRows)
def box27686_27_gram2378_right : Option (Grid 12) := box27686_27_gram2378_rightRows.map Grid.ofRows
theorem box27686_27_gram2378_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2377_left 0 0 1 7 (-72975927561993) true = box27686_27_gram2378_right := by decide +kernel

def box27686_27_gram2379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2378_left.bind (run row27686Orientation.signs 3 0x321021303271))).map Grid.toRows)
def box27686_27_gram2379_run0 : Option (Grid 12) := box27686_27_gram2379_run0Rows.map Grid.ofRows
theorem box27686_27_gram2379_run0_eq : (box27686_27_gram2378_left.bind (run row27686Orientation.signs 3 0x321021303271)) = box27686_27_gram2379_run0 := by decide +kernel

theorem box27686_27_gram2379_run : box27686_27_gram2378_left.bind (run row27686Orientation.signs 3 0x321021303271) = box27686_27_gram2379_run0 :=
  box27686_27_gram2379_run0_eq

def box27686_27_gram2379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2379_run0 0 0 3 7 (91191764884487) false).map Grid.toRows)
def box27686_27_gram2379_left : Option (Grid 12) := box27686_27_gram2379_leftRows.map Grid.ofRows
theorem box27686_27_gram2379_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2379_run0 0 0 3 7 (91191764884487) false = box27686_27_gram2379_left := by decide +kernel

def box27686_27_gram2379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2379_run0 0 0 3 7 (91191764884487) true).map Grid.toRows)
def box27686_27_gram2379_right : Option (Grid 12) := box27686_27_gram2379_rightRows.map Grid.ofRows
theorem box27686_27_gram2379_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2379_run0 0 0 3 7 (91191764884487) true = box27686_27_gram2379_right := by decide +kernel

theorem box27686_27_gram2380_run : box27686_27_gram2379_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2379_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2379_left

def box27686_27_gram2380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2379_left 0 0 1 10 (141186272924059) false).map Grid.toRows)
def box27686_27_gram2380_left : Option (Grid 12) := box27686_27_gram2380_leftRows.map Grid.ofRows
theorem box27686_27_gram2380_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2379_left 0 0 1 10 (141186272924059) false = box27686_27_gram2380_left := by decide +kernel

def box27686_27_gram2380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2379_left 0 0 1 10 (141186272924059) true).map Grid.toRows)
def box27686_27_gram2380_right : Option (Grid 12) := box27686_27_gram2380_rightRows.map Grid.ofRows
theorem box27686_27_gram2380_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2379_left 0 0 1 10 (141186272924059) true = box27686_27_gram2380_right := by decide +kernel

theorem box27686_27_gram2428_run : box27686_27_gram2378_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2378_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2378_right

def box27686_27_gram2428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2378_right 0 0 3 7 (91191764884487) false).map Grid.toRows)
def box27686_27_gram2428_left : Option (Grid 12) := box27686_27_gram2428_leftRows.map Grid.ofRows
theorem box27686_27_gram2428_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2378_right 0 0 3 7 (91191764884487) false = box27686_27_gram2428_left := by decide +kernel

def box27686_27_gram2428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2378_right 0 0 3 7 (91191764884487) true).map Grid.toRows)
def box27686_27_gram2428_right : Option (Grid 12) := box27686_27_gram2428_rightRows.map Grid.ofRows
theorem box27686_27_gram2428_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2378_right 0 0 3 7 (91191764884487) true = box27686_27_gram2428_right := by decide +kernel

theorem box27686_27_gram2429_run : box27686_27_gram2428_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2428_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2428_left

def box27686_27_gram2429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2428_left 0 0 1 10 (141186272924059) false).map Grid.toRows)
def box27686_27_gram2429_left : Option (Grid 12) := box27686_27_gram2429_leftRows.map Grid.ofRows
theorem box27686_27_gram2429_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2428_left 0 0 1 10 (141186272924059) false = box27686_27_gram2429_left := by decide +kernel

def box27686_27_gram2429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2428_left 0 0 1 10 (141186272924059) true).map Grid.toRows)
def box27686_27_gram2429_right : Option (Grid 12) := box27686_27_gram2429_rightRows.map Grid.ofRows
theorem box27686_27_gram2429_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2428_left 0 0 1 10 (141186272924059) true = box27686_27_gram2429_right := by decide +kernel

theorem box27686_27_gram2430_run : box27686_27_gram2429_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2429_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2429_left

def box27686_27_gram2430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2429_left 0 0 1 7 (-50603006150099) false).map Grid.toRows)
def box27686_27_gram2430_left : Option (Grid 12) := box27686_27_gram2430_leftRows.map Grid.ofRows
theorem box27686_27_gram2430_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2429_left 0 0 1 7 (-50603006150099) false = box27686_27_gram2430_left := by decide +kernel

def box27686_27_gram2430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2429_left 0 0 1 7 (-50603006150099) true).map Grid.toRows)
def box27686_27_gram2430_right : Option (Grid 12) := box27686_27_gram2430_rightRows.map Grid.ofRows
theorem box27686_27_gram2430_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2429_left 0 0 1 7 (-50603006150099) true = box27686_27_gram2430_right := by decide +kernel

theorem box27686_27_gram2431_run : box27686_27_gram2430_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2430_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2430_left

def box27686_27_gram2431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2430_left 0 0 3 7 (79414942789378) false).map Grid.toRows)
def box27686_27_gram2431_left : Option (Grid 12) := box27686_27_gram2431_leftRows.map Grid.ofRows
theorem box27686_27_gram2431_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2430_left 0 0 3 7 (79414942789378) false = box27686_27_gram2431_left := by decide +kernel

def box27686_27_gram2431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2430_left 0 0 3 7 (79414942789378) true).map Grid.toRows)
def box27686_27_gram2431_right : Option (Grid 12) := box27686_27_gram2431_rightRows.map Grid.ofRows
theorem box27686_27_gram2431_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2430_left 0 0 3 7 (79414942789378) true = box27686_27_gram2431_right := by decide +kernel

theorem box27686_27_gram2484_run : box27686_27_gram2430_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2430_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2430_right

def box27686_27_gram2484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2430_right 0 0 3 7 (79414942789378) false).map Grid.toRows)
def box27686_27_gram2484_left : Option (Grid 12) := box27686_27_gram2484_leftRows.map Grid.ofRows
theorem box27686_27_gram2484_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2430_right 0 0 3 7 (79414942789378) false = box27686_27_gram2484_left := by decide +kernel

def box27686_27_gram2484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2430_right 0 0 3 7 (79414942789378) true).map Grid.toRows)
def box27686_27_gram2484_right : Option (Grid 12) := box27686_27_gram2484_rightRows.map Grid.ofRows
theorem box27686_27_gram2484_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2430_right 0 0 3 7 (79414942789378) true = box27686_27_gram2484_right := by decide +kernel

theorem box27686_27_gram2523_run : box27686_27_gram2429_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2429_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2429_right

def box27686_27_gram2523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2429_right 0 0 1 7 (-50603006150099) false).map Grid.toRows)
def box27686_27_gram2523_left : Option (Grid 12) := box27686_27_gram2523_leftRows.map Grid.ofRows
theorem box27686_27_gram2523_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2429_right 0 0 1 7 (-50603006150099) false = box27686_27_gram2523_left := by decide +kernel

def box27686_27_gram2523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2429_right 0 0 1 7 (-50603006150099) true).map Grid.toRows)
def box27686_27_gram2523_right : Option (Grid 12) := box27686_27_gram2523_rightRows.map Grid.ofRows
theorem box27686_27_gram2523_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2429_right 0 0 1 7 (-50603006150099) true = box27686_27_gram2523_right := by decide +kernel

theorem box27686_27_gram2524_run : box27686_27_gram2523_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2523_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2523_left

def box27686_27_gram2524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2523_left 0 0 3 7 (79414942789378) false).map Grid.toRows)
def box27686_27_gram2524_left : Option (Grid 12) := box27686_27_gram2524_leftRows.map Grid.ofRows
theorem box27686_27_gram2524_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2523_left 0 0 3 7 (79414942789378) false = box27686_27_gram2524_left := by decide +kernel

def box27686_27_gram2524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2523_left 0 0 3 7 (79414942789378) true).map Grid.toRows)
def box27686_27_gram2524_right : Option (Grid 12) := box27686_27_gram2524_rightRows.map Grid.ofRows
theorem box27686_27_gram2524_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2523_left 0 0 3 7 (79414942789378) true = box27686_27_gram2524_right := by decide +kernel

theorem box27686_27_gram2572_run : box27686_27_gram2428_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2428_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2428_right

def box27686_27_gram2572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2428_right 0 0 1 10 (141186272924059) false).map Grid.toRows)
def box27686_27_gram2572_left : Option (Grid 12) := box27686_27_gram2572_leftRows.map Grid.ofRows
theorem box27686_27_gram2572_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2428_right 0 0 1 10 (141186272924059) false = box27686_27_gram2572_left := by decide +kernel

def box27686_27_gram2572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2428_right 0 0 1 10 (141186272924059) true).map Grid.toRows)
def box27686_27_gram2572_right : Option (Grid 12) := box27686_27_gram2572_rightRows.map Grid.ofRows
theorem box27686_27_gram2572_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2428_right 0 0 1 10 (141186272924059) true = box27686_27_gram2572_right := by decide +kernel

theorem box27686_27_gram2573_run : box27686_27_gram2572_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2572_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2572_left

def box27686_27_gram2573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2572_left 0 0 1 7 (-50603006150099) false).map Grid.toRows)
def box27686_27_gram2573_left : Option (Grid 12) := box27686_27_gram2573_leftRows.map Grid.ofRows
theorem box27686_27_gram2573_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2572_left 0 0 1 7 (-50603006150099) false = box27686_27_gram2573_left := by decide +kernel

def box27686_27_gram2573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2572_left 0 0 1 7 (-50603006150099) true).map Grid.toRows)
def box27686_27_gram2573_right : Option (Grid 12) := box27686_27_gram2573_rightRows.map Grid.ofRows
theorem box27686_27_gram2573_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2572_left 0 0 1 7 (-50603006150099) true = box27686_27_gram2573_right := by decide +kernel

def box27686_27_gram2664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram974_right.bind (run row27686Orientation.signs 4 0x9230321021303271))).map Grid.toRows)
def box27686_27_gram2664_run0 : Option (Grid 12) := box27686_27_gram2664_run0Rows.map Grid.ofRows
theorem box27686_27_gram2664_run0_eq : (box27686_27_gram974_right.bind (run row27686Orientation.signs 4 0x9230321021303271)) = box27686_27_gram2664_run0 := by decide +kernel

theorem box27686_27_gram2664_run : box27686_27_gram974_right.bind (run row27686Orientation.signs 4 0x9230321021303271) = box27686_27_gram2664_run0 :=
  box27686_27_gram2664_run0_eq

def box27686_27_gram2664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2664_run0 0 0 1 10 (118595035286888) false).map Grid.toRows)
def box27686_27_gram2664_left : Option (Grid 12) := box27686_27_gram2664_leftRows.map Grid.ofRows
theorem box27686_27_gram2664_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2664_run0 0 0 1 10 (118595035286888) false = box27686_27_gram2664_left := by decide +kernel

def box27686_27_gram2664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2664_run0 0 0 1 10 (118595035286888) true).map Grid.toRows)
def box27686_27_gram2664_right : Option (Grid 12) := box27686_27_gram2664_rightRows.map Grid.ofRows
theorem box27686_27_gram2664_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2664_run0 0 0 1 10 (118595035286888) true = box27686_27_gram2664_right := by decide +kernel

theorem box27686_27_gram2665_run : box27686_27_gram2664_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2664_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2664_left

def box27686_27_gram2665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2664_left 0 0 1 7 (-76480314740443) false).map Grid.toRows)
def box27686_27_gram2665_left : Option (Grid 12) := box27686_27_gram2665_leftRows.map Grid.ofRows
theorem box27686_27_gram2665_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2664_left 0 0 1 7 (-76480314740443) false = box27686_27_gram2665_left := by decide +kernel

def box27686_27_gram2665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2664_left 0 0 1 7 (-76480314740443) true).map Grid.toRows)
def box27686_27_gram2665_right : Option (Grid 12) := box27686_27_gram2665_rightRows.map Grid.ofRows
theorem box27686_27_gram2665_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2664_left 0 0 1 7 (-76480314740443) true = box27686_27_gram2665_right := by decide +kernel

theorem box27686_27_gram2667_run : box27686_27_gram2665_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2665_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2665_right

def box27686_27_gram2667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2665_right 0 0 3 7 (161852697455138) false).map Grid.toRows)
def box27686_27_gram2667_left : Option (Grid 12) := box27686_27_gram2667_leftRows.map Grid.ofRows
theorem box27686_27_gram2667_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2665_right 0 0 3 7 (161852697455138) false = box27686_27_gram2667_left := by decide +kernel

def box27686_27_gram2667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2665_right 0 0 3 7 (161852697455138) true).map Grid.toRows)
def box27686_27_gram2667_right : Option (Grid 12) := box27686_27_gram2667_rightRows.map Grid.ofRows
theorem box27686_27_gram2667_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2665_right 0 0 3 7 (161852697455138) true = box27686_27_gram2667_right := by decide +kernel

theorem box27686_27_gram2668_run : box27686_27_gram2667_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2667_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2667_left

def box27686_27_gram2668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2667_left 0 0 1 10 (73412560012546) false).map Grid.toRows)
def box27686_27_gram2668_left : Option (Grid 12) := box27686_27_gram2668_leftRows.map Grid.ofRows
theorem box27686_27_gram2668_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2667_left 0 0 1 10 (73412560012546) false = box27686_27_gram2668_left := by decide +kernel

def box27686_27_gram2668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2667_left 0 0 1 10 (73412560012546) true).map Grid.toRows)
def box27686_27_gram2668_right : Option (Grid 12) := box27686_27_gram2668_rightRows.map Grid.ofRows
theorem box27686_27_gram2668_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2667_left 0 0 1 10 (73412560012546) true = box27686_27_gram2668_right := by decide +kernel

theorem box27686_27_gram2680_run : box27686_27_gram2668_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2668_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2668_right

def box27686_27_gram2680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2668_right 0 0 1 7 (-52355199739324) false).map Grid.toRows)
def box27686_27_gram2680_left : Option (Grid 12) := box27686_27_gram2680_leftRows.map Grid.ofRows
theorem box27686_27_gram2680_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2668_right 0 0 1 7 (-52355199739324) false = box27686_27_gram2680_left := by decide +kernel

def box27686_27_gram2680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2668_right 0 0 1 7 (-52355199739324) true).map Grid.toRows)
def box27686_27_gram2680_right : Option (Grid 12) := box27686_27_gram2680_rightRows.map Grid.ofRows
theorem box27686_27_gram2680_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2668_right 0 0 1 7 (-52355199739324) true = box27686_27_gram2680_right := by decide +kernel

def box27686_27_gram2686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2680_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_27_gram2686_run0 : Option (Grid 12) := box27686_27_gram2686_run0Rows.map Grid.ofRows
theorem box27686_27_gram2686_run0_eq : (box27686_27_gram2680_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_27_gram2686_run0 := by decide +kernel

theorem box27686_27_gram2686_run : box27686_27_gram2680_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_27_gram2686_run0 :=
  box27686_27_gram2686_run0_eq

def box27686_27_gram2686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2686_run0 0 0 3 7 (138299053264921) false).map Grid.toRows)
def box27686_27_gram2686_left : Option (Grid 12) := box27686_27_gram2686_leftRows.map Grid.ofRows
theorem box27686_27_gram2686_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2686_run0 0 0 3 7 (138299053264921) false = box27686_27_gram2686_left := by decide +kernel

def box27686_27_gram2686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2686_run0 0 0 3 7 (138299053264921) true).map Grid.toRows)
def box27686_27_gram2686_right : Option (Grid 12) := box27686_27_gram2686_rightRows.map Grid.ofRows
theorem box27686_27_gram2686_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2686_run0 0 0 3 7 (138299053264921) true = box27686_27_gram2686_right := by decide +kernel

def box27686_27_gram2687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2686_left.bind (run row27686Orientation.signs 2 0xa273a371))).map Grid.toRows)
def box27686_27_gram2687_run0 : Option (Grid 12) := box27686_27_gram2687_run0Rows.map Grid.ofRows
theorem box27686_27_gram2687_run0_eq : (box27686_27_gram2686_left.bind (run row27686Orientation.signs 2 0xa273a371)) = box27686_27_gram2687_run0 := by decide +kernel

theorem box27686_27_gram2687_run : box27686_27_gram2686_left.bind (run row27686Orientation.signs 2 0xa273a371) = box27686_27_gram2687_run0 :=
  box27686_27_gram2687_run0_eq

def box27686_27_gram2687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2687_run0 0 0 1 10 (96003797649717) false).map Grid.toRows)
def box27686_27_gram2687_left : Option (Grid 12) := box27686_27_gram2687_leftRows.map Grid.ofRows
theorem box27686_27_gram2687_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2687_run0 0 0 1 10 (96003797649717) false = box27686_27_gram2687_left := by decide +kernel

def box27686_27_gram2687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2687_run0 0 0 1 10 (96003797649717) true).map Grid.toRows)
def box27686_27_gram2687_right : Option (Grid 12) := box27686_27_gram2687_rightRows.map Grid.ofRows
theorem box27686_27_gram2687_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2687_run0 0 0 1 10 (96003797649717) true = box27686_27_gram2687_right := by decide +kernel

theorem box27686_27_gram2688_run : box27686_27_gram2687_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2687_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2687_left

def box27686_27_gram2688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2687_left 0 0 1 7 (-40292642238764) false).map Grid.toRows)
def box27686_27_gram2688_left : Option (Grid 12) := box27686_27_gram2688_leftRows.map Grid.ofRows
theorem box27686_27_gram2688_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2687_left 0 0 1 7 (-40292642238764) false = box27686_27_gram2688_left := by decide +kernel

def box27686_27_gram2688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2687_left 0 0 1 7 (-40292642238764) true).map Grid.toRows)
def box27686_27_gram2688_right : Option (Grid 12) := box27686_27_gram2688_rightRows.map Grid.ofRows
theorem box27686_27_gram2688_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2687_left 0 0 1 7 (-40292642238764) true = box27686_27_gram2688_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
