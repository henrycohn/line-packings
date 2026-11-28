module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_20_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (207482242207841, 207666960161307)))).map Grid.toRows)
def box27686_20_start : Option (Grid 12) := box27686_20_startRows.map Grid.ofRows
theorem box27686_20_start_eq : (some (angleStart row27686Pattern row27686Cuts (207482242207841, 207666960161307))) = box27686_20_start := by decide +kernel

def box27686_20_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_start.bind (run row27686Orientation.signs 2 0x43909140))).map Grid.toRows)
def box27686_20_gram0_run0 : Option (Grid 12) := box27686_20_gram0_run0Rows.map Grid.ofRows
theorem box27686_20_gram0_run0_eq : (box27686_20_start.bind (run row27686Orientation.signs 2 0x43909140)) = box27686_20_gram0_run0 := by decide +kernel

theorem box27686_20_gram0_run : box27686_20_start.bind (run row27686Orientation.signs 2 0x43909140) = box27686_20_gram0_run0 :=
  box27686_20_gram0_run0_eq

def box27686_20_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram0_run0 0 0 3 7 (17587172896734) false).map Grid.toRows)
def box27686_20_gram0_left : Option (Grid 12) := box27686_20_gram0_leftRows.map Grid.ofRows
theorem box27686_20_gram0_left_eq : splitChild? row27686Orientation.signs box27686_20_gram0_run0 0 0 3 7 (17587172896734) false = box27686_20_gram0_left := by decide +kernel

def box27686_20_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram0_run0 0 0 3 7 (17587172896734) true).map Grid.toRows)
def box27686_20_gram0_right : Option (Grid 12) := box27686_20_gram0_rightRows.map Grid.ofRows
theorem box27686_20_gram0_right_eq : splitChild? row27686Orientation.signs box27686_20_gram0_run0 0 0 3 7 (17587172896734) true = box27686_20_gram0_right := by decide +kernel

theorem box27686_20_gram1_run : box27686_20_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram0_left

def box27686_20_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram0_left 0 0 3 7 (-77452720735552) false).map Grid.toRows)
def box27686_20_gram1_left : Option (Grid 12) := box27686_20_gram1_leftRows.map Grid.ofRows
theorem box27686_20_gram1_left_eq : splitChild? row27686Orientation.signs box27686_20_gram0_left 0 0 3 7 (-77452720735552) false = box27686_20_gram1_left := by decide +kernel

def box27686_20_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram0_left 0 0 3 7 (-77452720735552) true).map Grid.toRows)
def box27686_20_gram1_right : Option (Grid 12) := box27686_20_gram1_rightRows.map Grid.ofRows
theorem box27686_20_gram1_right_eq : splitChild? row27686Orientation.signs box27686_20_gram0_left 0 0 3 7 (-77452720735552) true = box27686_20_gram1_right := by decide +kernel

theorem box27686_20_gram25_run : box27686_20_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1_right

def box27686_20_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1_right 0 0 1 7 (-116036339512779) false).map Grid.toRows)
def box27686_20_gram25_left : Option (Grid 12) := box27686_20_gram25_leftRows.map Grid.ofRows
theorem box27686_20_gram25_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1_right 0 0 1 7 (-116036339512779) false = box27686_20_gram25_left := by decide +kernel

def box27686_20_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1_right 0 0 1 7 (-116036339512779) true).map Grid.toRows)
def box27686_20_gram25_right : Option (Grid 12) := box27686_20_gram25_rightRows.map Grid.ofRows
theorem box27686_20_gram25_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1_right 0 0 1 7 (-116036339512779) true = box27686_20_gram25_right := by decide +kernel

def box27686_20_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram25_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
def box27686_20_gram26_run0 : Option (Grid 12) := box27686_20_gram26_run0Rows.map Grid.ofRows
theorem box27686_20_gram26_run0_eq : (box27686_20_gram25_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_20_gram26_run0 := by decide +kernel

theorem box27686_20_gram26_run : box27686_20_gram25_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_20_gram26_run0 :=
  box27686_20_gram26_run0_eq

def box27686_20_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram26_run0 0 0 1 10 (116036339512778) false).map Grid.toRows)
def box27686_20_gram26_left : Option (Grid 12) := box27686_20_gram26_leftRows.map Grid.ofRows
theorem box27686_20_gram26_left_eq : splitChild? row27686Orientation.signs box27686_20_gram26_run0 0 0 1 10 (116036339512778) false = box27686_20_gram26_left := by decide +kernel

def box27686_20_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram26_run0 0 0 1 10 (116036339512778) true).map Grid.toRows)
def box27686_20_gram26_right : Option (Grid 12) := box27686_20_gram26_rightRows.map Grid.ofRows
theorem box27686_20_gram26_right_eq : splitChild? row27686Orientation.signs box27686_20_gram26_run0 0 0 1 10 (116036339512778) true = box27686_20_gram26_right := by decide +kernel

theorem box27686_20_gram104_run : box27686_20_gram26_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram26_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram26_right

def box27686_20_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram26_right 0 0 3 7 (-29932773919409) false).map Grid.toRows)
def box27686_20_gram104_left : Option (Grid 12) := box27686_20_gram104_leftRows.map Grid.ofRows
theorem box27686_20_gram104_left_eq : splitChild? row27686Orientation.signs box27686_20_gram26_right 0 0 3 7 (-29932773919409) false = box27686_20_gram104_left := by decide +kernel

def box27686_20_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram26_right 0 0 3 7 (-29932773919409) true).map Grid.toRows)
def box27686_20_gram104_right : Option (Grid 12) := box27686_20_gram104_rightRows.map Grid.ofRows
theorem box27686_20_gram104_right_eq : splitChild? row27686Orientation.signs box27686_20_gram26_right 0 0 3 7 (-29932773919409) true = box27686_20_gram104_right := by decide +kernel

def box27686_20_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram104_right.bind (run row27686Orientation.signs 1 0x3270))).map Grid.toRows)
def box27686_20_gram138_run0 : Option (Grid 12) := box27686_20_gram138_run0Rows.map Grid.ofRows
theorem box27686_20_gram138_run0_eq : (box27686_20_gram104_right.bind (run row27686Orientation.signs 1 0x3270)) = box27686_20_gram138_run0 := by decide +kernel

theorem box27686_20_gram138_run : box27686_20_gram104_right.bind (run row27686Orientation.signs 1 0x3270) = box27686_20_gram138_run0 :=
  box27686_20_gram138_run0_eq

def box27686_20_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram138_run0 0 0 1 10 (161851649837042) false).map Grid.toRows)
def box27686_20_gram138_left : Option (Grid 12) := box27686_20_gram138_leftRows.map Grid.ofRows
theorem box27686_20_gram138_left_eq : splitChild? row27686Orientation.signs box27686_20_gram138_run0 0 0 1 10 (161851649837042) false = box27686_20_gram138_left := by decide +kernel

def box27686_20_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram138_run0 0 0 1 10 (161851649837042) true).map Grid.toRows)
def box27686_20_gram138_right : Option (Grid 12) := box27686_20_gram138_rightRows.map Grid.ofRows
theorem box27686_20_gram138_right_eq : splitChild? row27686Orientation.signs box27686_20_gram138_run0 0 0 1 10 (161851649837042) true = box27686_20_gram138_right := by decide +kernel

theorem box27686_20_gram139_run : box27686_20_gram138_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram138_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram138_left

def box27686_20_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram138_left 0 0 1 7 (-161851649837043) false).map Grid.toRows)
def box27686_20_gram139_left : Option (Grid 12) := box27686_20_gram139_leftRows.map Grid.ofRows
theorem box27686_20_gram139_left_eq : splitChild? row27686Orientation.signs box27686_20_gram138_left 0 0 1 7 (-161851649837043) false = box27686_20_gram139_left := by decide +kernel

def box27686_20_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram138_left 0 0 1 7 (-161851649837043) true).map Grid.toRows)
def box27686_20_gram139_right : Option (Grid 12) := box27686_20_gram139_rightRows.map Grid.ofRows
theorem box27686_20_gram139_right_eq : splitChild? row27686Orientation.signs box27686_20_gram138_left 0 0 1 7 (-161851649837043) true = box27686_20_gram139_right := by decide +kernel

def box27686_20_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram139_right.bind (run row27686Orientation.signs 4 0x435175a154a1a471))).map Grid.toRows)
def box27686_20_gram147_run0 : Option (Grid 12) := box27686_20_gram147_run0Rows.map Grid.ofRows
theorem box27686_20_gram147_run0_eq : (box27686_20_gram139_right.bind (run row27686Orientation.signs 4 0x435175a154a1a471)) = box27686_20_gram147_run0 := by decide +kernel

theorem box27686_20_gram147_run : box27686_20_gram139_right.bind (run row27686Orientation.signs 4 0x435175a154a1a471) = box27686_20_gram147_run0 :=
  box27686_20_gram147_run0_eq

def box27686_20_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram147_run0 0 0 3 7 (-6172800511338) false).map Grid.toRows)
def box27686_20_gram147_left : Option (Grid 12) := box27686_20_gram147_leftRows.map Grid.ofRows
theorem box27686_20_gram147_left_eq : splitChild? row27686Orientation.signs box27686_20_gram147_run0 0 0 3 7 (-6172800511338) false = box27686_20_gram147_left := by decide +kernel

def box27686_20_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram147_run0 0 0 3 7 (-6172800511338) true).map Grid.toRows)
def box27686_20_gram147_right : Option (Grid 12) := box27686_20_gram147_rightRows.map Grid.ofRows
theorem box27686_20_gram147_right_eq : splitChild? row27686Orientation.signs box27686_20_gram147_run0 0 0 3 7 (-6172800511338) true = box27686_20_gram147_right := by decide +kernel

theorem box27686_20_gram235_run : box27686_20_gram25_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram25_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram25_right

def box27686_20_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram25_right 0 0 1 10 (116036339512778) false).map Grid.toRows)
def box27686_20_gram235_left : Option (Grid 12) := box27686_20_gram235_leftRows.map Grid.ofRows
theorem box27686_20_gram235_left_eq : splitChild? row27686Orientation.signs box27686_20_gram25_right 0 0 1 10 (116036339512778) false = box27686_20_gram235_left := by decide +kernel

def box27686_20_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram25_right 0 0 1 10 (116036339512778) true).map Grid.toRows)
def box27686_20_gram235_right : Option (Grid 12) := box27686_20_gram235_rightRows.map Grid.ofRows
theorem box27686_20_gram235_right_eq : splitChild? row27686Orientation.signs box27686_20_gram25_right 0 0 1 10 (116036339512778) true = box27686_20_gram235_right := by decide +kernel

theorem box27686_20_gram236_run : box27686_20_gram235_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram235_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram235_left

def box27686_20_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram235_left 0 0 3 7 (-29932773919409) false).map Grid.toRows)
def box27686_20_gram236_left : Option (Grid 12) := box27686_20_gram236_leftRows.map Grid.ofRows
theorem box27686_20_gram236_left_eq : splitChild? row27686Orientation.signs box27686_20_gram235_left 0 0 3 7 (-29932773919409) false = box27686_20_gram236_left := by decide +kernel

def box27686_20_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram235_left 0 0 3 7 (-29932773919409) true).map Grid.toRows)
def box27686_20_gram236_right : Option (Grid 12) := box27686_20_gram236_rightRows.map Grid.ofRows
theorem box27686_20_gram236_right_eq : splitChild? row27686Orientation.signs box27686_20_gram235_left 0 0 3 7 (-29932773919409) true = box27686_20_gram236_right := by decide +kernel

def box27686_20_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram236_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_20_gram264_run0 : Option (Grid 12) := box27686_20_gram264_run0Rows.map Grid.ofRows
theorem box27686_20_gram264_run0_eq : (box27686_20_gram236_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_20_gram264_run0 := by decide +kernel

theorem box27686_20_gram264_run : box27686_20_gram236_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_20_gram264_run0 :=
  box27686_20_gram264_run0_eq

def box27686_20_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram264_run0 0 0 1 7 (-70221029188515) false).map Grid.toRows)
def box27686_20_gram264_left : Option (Grid 12) := box27686_20_gram264_leftRows.map Grid.ofRows
theorem box27686_20_gram264_left_eq : splitChild? row27686Orientation.signs box27686_20_gram264_run0 0 0 1 7 (-70221029188515) false = box27686_20_gram264_left := by decide +kernel

def box27686_20_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram264_run0 0 0 1 7 (-70221029188515) true).map Grid.toRows)
def box27686_20_gram264_right : Option (Grid 12) := box27686_20_gram264_rightRows.map Grid.ofRows
theorem box27686_20_gram264_right_eq : splitChild? row27686Orientation.signs box27686_20_gram264_run0 0 0 1 7 (-70221029188515) true = box27686_20_gram264_right := by decide +kernel

theorem box27686_20_gram265_run : box27686_20_gram264_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram264_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram264_left

def box27686_20_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram264_left 0 0 1 10 (70221029188514) false).map Grid.toRows)
def box27686_20_gram265_left : Option (Grid 12) := box27686_20_gram265_leftRows.map Grid.ofRows
theorem box27686_20_gram265_left_eq : splitChild? row27686Orientation.signs box27686_20_gram264_left 0 0 1 10 (70221029188514) false = box27686_20_gram265_left := by decide +kernel

def box27686_20_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram264_left 0 0 1 10 (70221029188514) true).map Grid.toRows)
def box27686_20_gram265_right : Option (Grid 12) := box27686_20_gram265_rightRows.map Grid.ofRows
theorem box27686_20_gram265_right_eq : splitChild? row27686Orientation.signs box27686_20_gram264_left 0 0 1 10 (70221029188514) true = box27686_20_gram265_right := by decide +kernel

theorem box27686_20_gram281_run : box27686_20_gram265_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram265_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram265_right

def box27686_20_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram265_right 0 0 3 7 (-6172800511338) false).map Grid.toRows)
def box27686_20_gram281_left : Option (Grid 12) := box27686_20_gram281_leftRows.map Grid.ofRows
theorem box27686_20_gram281_left_eq : splitChild? row27686Orientation.signs box27686_20_gram265_right 0 0 3 7 (-6172800511338) false = box27686_20_gram281_left := by decide +kernel

def box27686_20_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram265_right 0 0 3 7 (-6172800511338) true).map Grid.toRows)
def box27686_20_gram281_right : Option (Grid 12) := box27686_20_gram281_rightRows.map Grid.ofRows
theorem box27686_20_gram281_right_eq : splitChild? row27686Orientation.signs box27686_20_gram265_right 0 0 3 7 (-6172800511338) true = box27686_20_gram281_right := by decide +kernel

def box27686_20_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram264_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_20_gram314_run0 : Option (Grid 12) := box27686_20_gram314_run0Rows.map Grid.ofRows
theorem box27686_20_gram314_run0_eq : (box27686_20_gram264_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_20_gram314_run0 := by decide +kernel

theorem box27686_20_gram314_run : box27686_20_gram264_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_20_gram314_run0 :=
  box27686_20_gram314_run0_eq

def box27686_20_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram314_run0 0 0 1 10 (70221029188514) false).map Grid.toRows)
def box27686_20_gram314_left : Option (Grid 12) := box27686_20_gram314_leftRows.map Grid.ofRows
theorem box27686_20_gram314_left_eq : splitChild? row27686Orientation.signs box27686_20_gram314_run0 0 0 1 10 (70221029188514) false = box27686_20_gram314_left := by decide +kernel

def box27686_20_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram314_run0 0 0 1 10 (70221029188514) true).map Grid.toRows)
def box27686_20_gram314_right : Option (Grid 12) := box27686_20_gram314_rightRows.map Grid.ofRows
theorem box27686_20_gram314_right_eq : splitChild? row27686Orientation.signs box27686_20_gram314_run0 0 0 1 10 (70221029188514) true = box27686_20_gram314_right := by decide +kernel

def box27686_20_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram314_left.bind (run row27686Orientation.signs 14 0x217387a1213032102173213032102173321021732130321021732130))).map Grid.toRows)
def box27686_20_gram315_run0 : Option (Grid 12) := box27686_20_gram315_run0Rows.map Grid.ofRows
theorem box27686_20_gram315_run0_eq : (box27686_20_gram314_left.bind (run row27686Orientation.signs 14 0x217387a1213032102173213032102173321021732130321021732130)) = box27686_20_gram315_run0 := by decide +kernel

theorem box27686_20_gram315_run : box27686_20_gram314_left.bind (run row27686Orientation.signs 14 0x217387a1213032102173213032102173321021732130321021732130) = box27686_20_gram315_run0 :=
  box27686_20_gram315_run0_eq

def box27686_20_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram315_run0 0 0 3 7 (-6172800511338) false).map Grid.toRows)
def box27686_20_gram315_left : Option (Grid 12) := box27686_20_gram315_leftRows.map Grid.ofRows
theorem box27686_20_gram315_left_eq : splitChild? row27686Orientation.signs box27686_20_gram315_run0 0 0 3 7 (-6172800511338) false = box27686_20_gram315_left := by decide +kernel

def box27686_20_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram315_run0 0 0 3 7 (-6172800511338) true).map Grid.toRows)
def box27686_20_gram315_right : Option (Grid 12) := box27686_20_gram315_rightRows.map Grid.ofRows
theorem box27686_20_gram315_right_eq : splitChild? row27686Orientation.signs box27686_20_gram315_run0 0 0 3 7 (-6172800511338) true = box27686_20_gram315_right := by decide +kernel

def box27686_20_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram314_right.bind (run row27686Orientation.signs 12 0x217321303210217332102173213032102173321021732130))).map Grid.toRows)
def box27686_20_gram328_run0 : Option (Grid 12) := box27686_20_gram328_run0Rows.map Grid.ofRows
theorem box27686_20_gram328_run0_eq : (box27686_20_gram314_right.bind (run row27686Orientation.signs 12 0x217321303210217332102173213032102173321021732130)) = box27686_20_gram328_run0 := by decide +kernel

theorem box27686_20_gram328_run : box27686_20_gram314_right.bind (run row27686Orientation.signs 12 0x217321303210217332102173213032102173321021732130) = box27686_20_gram328_run0 :=
  box27686_20_gram328_run0_eq

def box27686_20_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram328_run0 0 0 3 7 (-6172800511338) false).map Grid.toRows)
def box27686_20_gram328_left : Option (Grid 12) := box27686_20_gram328_leftRows.map Grid.ofRows
theorem box27686_20_gram328_left_eq : splitChild? row27686Orientation.signs box27686_20_gram328_run0 0 0 3 7 (-6172800511338) false = box27686_20_gram328_left := by decide +kernel

def box27686_20_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram328_run0 0 0 3 7 (-6172800511338) true).map Grid.toRows)
def box27686_20_gram328_right : Option (Grid 12) := box27686_20_gram328_rightRows.map Grid.ofRows
theorem box27686_20_gram328_right_eq : splitChild? row27686Orientation.signs box27686_20_gram328_run0 0 0 3 7 (-6172800511338) true = box27686_20_gram328_right := by decide +kernel

theorem box27686_20_gram355_run : box27686_20_gram235_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram235_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram235_right

def box27686_20_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram235_right 0 0 3 7 (-29932773919409) false).map Grid.toRows)
def box27686_20_gram355_left : Option (Grid 12) := box27686_20_gram355_leftRows.map Grid.ofRows
theorem box27686_20_gram355_left_eq : splitChild? row27686Orientation.signs box27686_20_gram235_right 0 0 3 7 (-29932773919409) false = box27686_20_gram355_left := by decide +kernel

def box27686_20_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram235_right 0 0 3 7 (-29932773919409) true).map Grid.toRows)
def box27686_20_gram355_right : Option (Grid 12) := box27686_20_gram355_rightRows.map Grid.ofRows
theorem box27686_20_gram355_right_eq : splitChild? row27686Orientation.signs box27686_20_gram235_right 0 0 3 7 (-29932773919409) true = box27686_20_gram355_right := by decide +kernel

def box27686_20_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram355_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_20_gram377_run0 : Option (Grid 12) := box27686_20_gram377_run0Rows.map Grid.ofRows
theorem box27686_20_gram377_run0_eq : (box27686_20_gram355_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_20_gram377_run0 := by decide +kernel

theorem box27686_20_gram377_run : box27686_20_gram355_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_20_gram377_run0 :=
  box27686_20_gram377_run0_eq

def box27686_20_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram377_run0 0 0 1 7 (-70221029188515) false).map Grid.toRows)
def box27686_20_gram377_left : Option (Grid 12) := box27686_20_gram377_leftRows.map Grid.ofRows
theorem box27686_20_gram377_left_eq : splitChild? row27686Orientation.signs box27686_20_gram377_run0 0 0 1 7 (-70221029188515) false = box27686_20_gram377_left := by decide +kernel

def box27686_20_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram377_run0 0 0 1 7 (-70221029188515) true).map Grid.toRows)
def box27686_20_gram377_right : Option (Grid 12) := box27686_20_gram377_rightRows.map Grid.ofRows
theorem box27686_20_gram377_right_eq : splitChild? row27686Orientation.signs box27686_20_gram377_run0 0 0 1 7 (-70221029188515) true = box27686_20_gram377_right := by decide +kernel

theorem box27686_20_gram378_run : box27686_20_gram377_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram377_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram377_left

def box27686_20_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram377_left 0 0 1 10 (161851649837042) false).map Grid.toRows)
def box27686_20_gram378_left : Option (Grid 12) := box27686_20_gram378_leftRows.map Grid.ofRows
theorem box27686_20_gram378_left_eq : splitChild? row27686Orientation.signs box27686_20_gram377_left 0 0 1 10 (161851649837042) false = box27686_20_gram378_left := by decide +kernel

def box27686_20_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram377_left 0 0 1 10 (161851649837042) true).map Grid.toRows)
def box27686_20_gram378_right : Option (Grid 12) := box27686_20_gram378_rightRows.map Grid.ofRows
theorem box27686_20_gram378_right_eq : splitChild? row27686Orientation.signs box27686_20_gram377_left 0 0 1 10 (161851649837042) true = box27686_20_gram378_right := by decide +kernel

def box27686_20_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram378_left.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
def box27686_20_gram379_run0 : Option (Grid 12) := box27686_20_gram379_run0Rows.map Grid.ofRows
theorem box27686_20_gram379_run0_eq : (box27686_20_gram378_left.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_20_gram379_run0 := by decide +kernel

theorem box27686_20_gram379_run : box27686_20_gram378_left.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_20_gram379_run0 :=
  box27686_20_gram379_run0_eq

def box27686_20_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram379_run0 0 0 3 7 (-6172800511338) false).map Grid.toRows)
def box27686_20_gram379_left : Option (Grid 12) := box27686_20_gram379_leftRows.map Grid.ofRows
theorem box27686_20_gram379_left_eq : splitChild? row27686Orientation.signs box27686_20_gram379_run0 0 0 3 7 (-6172800511338) false = box27686_20_gram379_left := by decide +kernel

def box27686_20_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram379_run0 0 0 3 7 (-6172800511338) true).map Grid.toRows)
def box27686_20_gram379_right : Option (Grid 12) := box27686_20_gram379_rightRows.map Grid.ofRows
theorem box27686_20_gram379_right_eq : splitChild? row27686Orientation.signs box27686_20_gram379_run0 0 0 3 7 (-6172800511338) true = box27686_20_gram379_right := by decide +kernel

def box27686_20_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram379_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
def box27686_20_gram380_run0 : Option (Grid 12) := box27686_20_gram380_run0Rows.map Grid.ofRows
theorem box27686_20_gram380_run0_eq : (box27686_20_gram379_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_20_gram380_run0 := by decide +kernel

theorem box27686_20_gram380_run : box27686_20_gram379_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_20_gram380_run0 :=
  box27686_20_gram380_run0_eq

def box27686_20_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram380_run0 0 0 1 7 (-93128684350647) false).map Grid.toRows)
def box27686_20_gram380_left : Option (Grid 12) := box27686_20_gram380_leftRows.map Grid.ofRows
theorem box27686_20_gram380_left_eq : splitChild? row27686Orientation.signs box27686_20_gram380_run0 0 0 1 7 (-93128684350647) false = box27686_20_gram380_left := by decide +kernel

def box27686_20_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram380_run0 0 0 1 7 (-93128684350647) true).map Grid.toRows)
def box27686_20_gram380_right : Option (Grid 12) := box27686_20_gram380_rightRows.map Grid.ofRows
theorem box27686_20_gram380_right_eq : splitChild? row27686Orientation.signs box27686_20_gram380_run0 0 0 1 7 (-93128684350647) true = box27686_20_gram380_right := by decide +kernel

def box27686_20_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram380_left.bind (run row27686Orientation.signs 5 0xa94195419143a4714371))).map Grid.toRows)
def box27686_20_gram381_run0 : Option (Grid 12) := box27686_20_gram381_run0Rows.map Grid.ofRows
theorem box27686_20_gram381_run0_eq : (box27686_20_gram380_left.bind (run row27686Orientation.signs 5 0xa94195419143a4714371)) = box27686_20_gram381_run0 := by decide +kernel

theorem box27686_20_gram381_run : box27686_20_gram380_left.bind (run row27686Orientation.signs 5 0xa94195419143a4714371) = box27686_20_gram381_run0 :=
  box27686_20_gram381_run0_eq

def box27686_20_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram381_run0 0 0 1 10 (138943994674910) false).map Grid.toRows)
def box27686_20_gram381_left : Option (Grid 12) := box27686_20_gram381_leftRows.map Grid.ofRows
theorem box27686_20_gram381_left_eq : splitChild? row27686Orientation.signs box27686_20_gram381_run0 0 0 1 10 (138943994674910) false = box27686_20_gram381_left := by decide +kernel

def box27686_20_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram381_run0 0 0 1 10 (138943994674910) true).map Grid.toRows)
def box27686_20_gram381_right : Option (Grid 12) := box27686_20_gram381_rightRows.map Grid.ofRows
theorem box27686_20_gram381_right_eq : splitChild? row27686Orientation.signs box27686_20_gram381_run0 0 0 1 10 (138943994674910) true = box27686_20_gram381_right := by decide +kernel

def box27686_20_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram381_right.bind (run row27686Orientation.signs 2 0xa471a371))).map Grid.toRows)
def box27686_20_gram401_run0 : Option (Grid 12) := box27686_20_gram401_run0Rows.map Grid.ofRows
theorem box27686_20_gram401_run0_eq : (box27686_20_gram381_right.bind (run row27686Orientation.signs 2 0xa471a371)) = box27686_20_gram401_run0 := by decide +kernel

theorem box27686_20_gram401_run : box27686_20_gram381_right.bind (run row27686Orientation.signs 2 0xa471a371) = box27686_20_gram401_run0 :=
  box27686_20_gram401_run0_eq

def box27686_20_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram401_run0 0 0 3 7 (-18052787215374) false).map Grid.toRows)
def box27686_20_gram401_left : Option (Grid 12) := box27686_20_gram401_leftRows.map Grid.ofRows
theorem box27686_20_gram401_left_eq : splitChild? row27686Orientation.signs box27686_20_gram401_run0 0 0 3 7 (-18052787215374) false = box27686_20_gram401_left := by decide +kernel

def box27686_20_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram401_run0 0 0 3 7 (-18052787215374) true).map Grid.toRows)
def box27686_20_gram401_right : Option (Grid 12) := box27686_20_gram401_rightRows.map Grid.ofRows
theorem box27686_20_gram401_right_eq : splitChild? row27686Orientation.signs box27686_20_gram401_run0 0 0 3 7 (-18052787215374) true = box27686_20_gram401_right := by decide +kernel

def box27686_20_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram380_right.bind (run row27686Orientation.signs 9 0x9230954132704375a97475a1a47197317031))).map Grid.toRows)
def box27686_20_gram424_run0 : Option (Grid 12) := box27686_20_gram424_run0Rows.map Grid.ofRows
theorem box27686_20_gram424_run0_eq : (box27686_20_gram380_right.bind (run row27686Orientation.signs 9 0x9230954132704375a97475a1a47197317031)) = box27686_20_gram424_run0 := by decide +kernel

theorem box27686_20_gram424_run : box27686_20_gram380_right.bind (run row27686Orientation.signs 9 0x9230954132704375a97475a1a47197317031) = box27686_20_gram424_run0 :=
  box27686_20_gram424_run0_eq

def box27686_20_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram424_run0 0 0 1 10 (138943994674910) false).map Grid.toRows)
def box27686_20_gram424_left : Option (Grid 12) := box27686_20_gram424_leftRows.map Grid.ofRows
theorem box27686_20_gram424_left_eq : splitChild? row27686Orientation.signs box27686_20_gram424_run0 0 0 1 10 (138943994674910) false = box27686_20_gram424_left := by decide +kernel

def box27686_20_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram424_run0 0 0 1 10 (138943994674910) true).map Grid.toRows)
def box27686_20_gram424_right : Option (Grid 12) := box27686_20_gram424_rightRows.map Grid.ofRows
theorem box27686_20_gram424_right_eq : splitChild? row27686Orientation.signs box27686_20_gram424_run0 0 0 1 10 (138943994674910) true = box27686_20_gram424_right := by decide +kernel

def box27686_20_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram424_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_20_gram425_run0 : Option (Grid 12) := box27686_20_gram425_run0Rows.map Grid.ofRows
theorem box27686_20_gram425_run0_eq : (box27686_20_gram424_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_20_gram425_run0 := by decide +kernel

theorem box27686_20_gram425_run : box27686_20_gram424_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_20_gram425_run0 :=
  box27686_20_gram425_run0_eq

def box27686_20_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram425_run0 0 0 3 7 (-18052787215374) false).map Grid.toRows)
def box27686_20_gram425_left : Option (Grid 12) := box27686_20_gram425_leftRows.map Grid.ofRows
theorem box27686_20_gram425_left_eq : splitChild? row27686Orientation.signs box27686_20_gram425_run0 0 0 3 7 (-18052787215374) false = box27686_20_gram425_left := by decide +kernel

def box27686_20_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram425_run0 0 0 3 7 (-18052787215374) true).map Grid.toRows)
def box27686_20_gram425_right : Option (Grid 12) := box27686_20_gram425_rightRows.map Grid.ofRows
theorem box27686_20_gram425_right_eq : splitChild? row27686Orientation.signs box27686_20_gram425_run0 0 0 3 7 (-18052787215374) true = box27686_20_gram425_right := by decide +kernel

theorem box27686_20_gram459_run : box27686_20_gram379_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram379_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram379_right

def box27686_20_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram379_right 0 0 1 7 (-93128684350647) false).map Grid.toRows)
def box27686_20_gram459_left : Option (Grid 12) := box27686_20_gram459_leftRows.map Grid.ofRows
theorem box27686_20_gram459_left_eq : splitChild? row27686Orientation.signs box27686_20_gram379_right 0 0 1 7 (-93128684350647) false = box27686_20_gram459_left := by decide +kernel

def box27686_20_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram379_right 0 0 1 7 (-93128684350647) true).map Grid.toRows)
def box27686_20_gram459_right : Option (Grid 12) := box27686_20_gram459_rightRows.map Grid.ofRows
theorem box27686_20_gram459_right_eq : splitChild? row27686Orientation.signs box27686_20_gram379_right 0 0 1 7 (-93128684350647) true = box27686_20_gram459_right := by decide +kernel

def box27686_20_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram459_left.bind (run row27686Orientation.signs 7 0x9230a941954132704375a4715471))).map Grid.toRows)
def box27686_20_gram460_run0 : Option (Grid 12) := box27686_20_gram460_run0Rows.map Grid.ofRows
theorem box27686_20_gram460_run0_eq : (box27686_20_gram459_left.bind (run row27686Orientation.signs 7 0x9230a941954132704375a4715471)) = box27686_20_gram460_run0 := by decide +kernel

theorem box27686_20_gram460_run : box27686_20_gram459_left.bind (run row27686Orientation.signs 7 0x9230a941954132704375a4715471) = box27686_20_gram460_run0 :=
  box27686_20_gram460_run0_eq

def box27686_20_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram460_run0 0 0 1 10 (138943994674910) false).map Grid.toRows)
def box27686_20_gram460_left : Option (Grid 12) := box27686_20_gram460_leftRows.map Grid.ofRows
theorem box27686_20_gram460_left_eq : splitChild? row27686Orientation.signs box27686_20_gram460_run0 0 0 1 10 (138943994674910) false = box27686_20_gram460_left := by decide +kernel

def box27686_20_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram460_run0 0 0 1 10 (138943994674910) true).map Grid.toRows)
def box27686_20_gram460_right : Option (Grid 12) := box27686_20_gram460_rightRows.map Grid.ofRows
theorem box27686_20_gram460_right_eq : splitChild? row27686Orientation.signs box27686_20_gram460_run0 0 0 1 10 (138943994674910) true = box27686_20_gram460_right := by decide +kernel

theorem box27686_20_gram474_run : box27686_20_gram460_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram460_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram460_right

def box27686_20_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram460_right 0 0 3 7 (5707186192698) false).map Grid.toRows)
def box27686_20_gram474_left : Option (Grid 12) := box27686_20_gram474_leftRows.map Grid.ofRows
theorem box27686_20_gram474_left_eq : splitChild? row27686Orientation.signs box27686_20_gram460_right 0 0 3 7 (5707186192698) false = box27686_20_gram474_left := by decide +kernel

def box27686_20_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram460_right 0 0 3 7 (5707186192698) true).map Grid.toRows)
def box27686_20_gram474_right : Option (Grid 12) := box27686_20_gram474_rightRows.map Grid.ofRows
theorem box27686_20_gram474_right_eq : splitChild? row27686Orientation.signs box27686_20_gram460_right 0 0 3 7 (5707186192698) true = box27686_20_gram474_right := by decide +kernel

def box27686_20_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram459_right.bind (run row27686Orientation.signs 6 0x92309541327043a7a471a371))).map Grid.toRows)
def box27686_20_gram503_run0 : Option (Grid 12) := box27686_20_gram503_run0Rows.map Grid.ofRows
theorem box27686_20_gram503_run0_eq : (box27686_20_gram459_right.bind (run row27686Orientation.signs 6 0x92309541327043a7a471a371)) = box27686_20_gram503_run0 := by decide +kernel

theorem box27686_20_gram503_run : box27686_20_gram459_right.bind (run row27686Orientation.signs 6 0x92309541327043a7a471a371) = box27686_20_gram503_run0 :=
  box27686_20_gram503_run0_eq

def box27686_20_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram503_run0 0 0 1 10 (138943994674910) false).map Grid.toRows)
def box27686_20_gram503_left : Option (Grid 12) := box27686_20_gram503_leftRows.map Grid.ofRows
theorem box27686_20_gram503_left_eq : splitChild? row27686Orientation.signs box27686_20_gram503_run0 0 0 1 10 (138943994674910) false = box27686_20_gram503_left := by decide +kernel

def box27686_20_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram503_run0 0 0 1 10 (138943994674910) true).map Grid.toRows)
def box27686_20_gram503_right : Option (Grid 12) := box27686_20_gram503_rightRows.map Grid.ofRows
theorem box27686_20_gram503_right_eq : splitChild? row27686Orientation.signs box27686_20_gram503_run0 0 0 1 10 (138943994674910) true = box27686_20_gram503_right := by decide +kernel

def box27686_20_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram503_left.bind (run row27686Orientation.signs 1 0xa941))).map Grid.toRows)
def box27686_20_gram504_run0 : Option (Grid 12) := box27686_20_gram504_run0Rows.map Grid.ofRows
theorem box27686_20_gram504_run0_eq : (box27686_20_gram503_left.bind (run row27686Orientation.signs 1 0xa941)) = box27686_20_gram504_run0 := by decide +kernel

theorem box27686_20_gram504_run : box27686_20_gram503_left.bind (run row27686Orientation.signs 1 0xa941) = box27686_20_gram504_run0 :=
  box27686_20_gram504_run0_eq

def box27686_20_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram504_run0 0 0 3 7 (5707186192698) false).map Grid.toRows)
def box27686_20_gram504_left : Option (Grid 12) := box27686_20_gram504_leftRows.map Grid.ofRows
theorem box27686_20_gram504_left_eq : splitChild? row27686Orientation.signs box27686_20_gram504_run0 0 0 3 7 (5707186192698) false = box27686_20_gram504_left := by decide +kernel

def box27686_20_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram504_run0 0 0 3 7 (5707186192698) true).map Grid.toRows)
def box27686_20_gram504_right : Option (Grid 12) := box27686_20_gram504_rightRows.map Grid.ofRows
theorem box27686_20_gram504_right_eq : splitChild? row27686Orientation.signs box27686_20_gram504_run0 0 0 3 7 (5707186192698) true = box27686_20_gram504_right := by decide +kernel

def box27686_20_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram503_right.bind (run row27686Orientation.signs 3 0x87a175a1a931))).map Grid.toRows)
def box27686_20_gram525_run0 : Option (Grid 12) := box27686_20_gram525_run0Rows.map Grid.ofRows
theorem box27686_20_gram525_run0_eq : (box27686_20_gram503_right.bind (run row27686Orientation.signs 3 0x87a175a1a931)) = box27686_20_gram525_run0 := by decide +kernel

theorem box27686_20_gram525_run : box27686_20_gram503_right.bind (run row27686Orientation.signs 3 0x87a175a1a931) = box27686_20_gram525_run0 :=
  box27686_20_gram525_run0_eq

def box27686_20_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram525_run0 0 0 3 7 (5707186192698) false).map Grid.toRows)
def box27686_20_gram525_left : Option (Grid 12) := box27686_20_gram525_leftRows.map Grid.ofRows
theorem box27686_20_gram525_left_eq : splitChild? row27686Orientation.signs box27686_20_gram525_run0 0 0 3 7 (5707186192698) false = box27686_20_gram525_left := by decide +kernel

def box27686_20_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram525_run0 0 0 3 7 (5707186192698) true).map Grid.toRows)
def box27686_20_gram525_right : Option (Grid 12) := box27686_20_gram525_rightRows.map Grid.ofRows
theorem box27686_20_gram525_right_eq : splitChild? row27686Orientation.signs box27686_20_gram525_run0 0 0 3 7 (5707186192698) true = box27686_20_gram525_right := by decide +kernel

def box27686_20_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram378_right.bind (run row27686Orientation.signs 4 0x43a754a1a471a351))).map Grid.toRows)
def box27686_20_gram548_run0 : Option (Grid 12) := box27686_20_gram548_run0Rows.map Grid.ofRows
theorem box27686_20_gram548_run0_eq : (box27686_20_gram378_right.bind (run row27686Orientation.signs 4 0x43a754a1a471a351)) = box27686_20_gram548_run0 := by decide +kernel

theorem box27686_20_gram548_run : box27686_20_gram378_right.bind (run row27686Orientation.signs 4 0x43a754a1a471a351) = box27686_20_gram548_run0 :=
  box27686_20_gram548_run0_eq

def box27686_20_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram548_run0 0 0 3 7 (-6172800511338) false).map Grid.toRows)
def box27686_20_gram548_left : Option (Grid 12) := box27686_20_gram548_leftRows.map Grid.ofRows
theorem box27686_20_gram548_left_eq : splitChild? row27686Orientation.signs box27686_20_gram548_run0 0 0 3 7 (-6172800511338) false = box27686_20_gram548_left := by decide +kernel

def box27686_20_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram548_run0 0 0 3 7 (-6172800511338) true).map Grid.toRows)
def box27686_20_gram548_right : Option (Grid 12) := box27686_20_gram548_rightRows.map Grid.ofRows
theorem box27686_20_gram548_right_eq : splitChild? row27686Orientation.signs box27686_20_gram548_run0 0 0 3 7 (-6172800511338) true = box27686_20_gram548_right := by decide +kernel

def box27686_20_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram377_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_20_gram569_run0 : Option (Grid 12) := box27686_20_gram569_run0Rows.map Grid.ofRows
theorem box27686_20_gram569_run0_eq : (box27686_20_gram377_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_20_gram569_run0 := by decide +kernel

theorem box27686_20_gram569_run : box27686_20_gram377_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_20_gram569_run0 :=
  box27686_20_gram569_run0_eq

def box27686_20_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram569_run0 0 0 1 10 (146445253780928) false).map Grid.toRows)
def box27686_20_gram569_left : Option (Grid 12) := box27686_20_gram569_leftRows.map Grid.ofRows
theorem box27686_20_gram569_left_eq : splitChild? row27686Orientation.signs box27686_20_gram569_run0 0 0 1 10 (146445253780928) false = box27686_20_gram569_left := by decide +kernel

def box27686_20_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram569_run0 0 0 1 10 (146445253780928) true).map Grid.toRows)
def box27686_20_gram569_right : Option (Grid 12) := box27686_20_gram569_rightRows.map Grid.ofRows
theorem box27686_20_gram569_right_eq : splitChild? row27686Orientation.signs box27686_20_gram569_run0 0 0 1 10 (146445253780928) true = box27686_20_gram569_right := by decide +kernel

def box27686_20_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram569_left.bind (run row27686Orientation.signs 4 0x2173321021732130))).map Grid.toRows)
def box27686_20_gram570_run0 : Option (Grid 12) := box27686_20_gram570_run0Rows.map Grid.ofRows
theorem box27686_20_gram570_run0_eq : (box27686_20_gram569_left.bind (run row27686Orientation.signs 4 0x2173321021732130)) = box27686_20_gram570_run0 := by decide +kernel

theorem box27686_20_gram570_run : box27686_20_gram569_left.bind (run row27686Orientation.signs 4 0x2173321021732130) = box27686_20_gram570_run0 :=
  box27686_20_gram570_run0_eq

def box27686_20_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram570_run0 0 0 3 7 (-6172800511338) false).map Grid.toRows)
def box27686_20_gram570_left : Option (Grid 12) := box27686_20_gram570_leftRows.map Grid.ofRows
theorem box27686_20_gram570_left_eq : splitChild? row27686Orientation.signs box27686_20_gram570_run0 0 0 3 7 (-6172800511338) false = box27686_20_gram570_left := by decide +kernel

def box27686_20_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram570_run0 0 0 3 7 (-6172800511338) true).map Grid.toRows)
def box27686_20_gram570_right : Option (Grid 12) := box27686_20_gram570_rightRows.map Grid.ofRows
theorem box27686_20_gram570_right_eq : splitChild? row27686Orientation.signs box27686_20_gram570_run0 0 0 3 7 (-6172800511338) true = box27686_20_gram570_right := by decide +kernel

def box27686_20_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram570_right.bind (run row27686Orientation.signs 11 0x217375a1213032102173923021303210217332102173))).map Grid.toRows)
def box27686_20_gram582_run0 : Option (Grid 12) := box27686_20_gram582_run0Rows.map Grid.ofRows
theorem box27686_20_gram582_run0_eq : (box27686_20_gram570_right.bind (run row27686Orientation.signs 11 0x217375a1213032102173923021303210217332102173)) = box27686_20_gram582_run0 := by decide +kernel

theorem box27686_20_gram582_run : box27686_20_gram570_right.bind (run row27686Orientation.signs 11 0x217375a1213032102173923021303210217332102173) = box27686_20_gram582_run0 :=
  box27686_20_gram582_run0_eq

def box27686_20_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram582_run0 0 0 1 7 (-47875830256823) false).map Grid.toRows)
def box27686_20_gram582_left : Option (Grid 12) := box27686_20_gram582_leftRows.map Grid.ofRows
theorem box27686_20_gram582_left_eq : splitChild? row27686Orientation.signs box27686_20_gram582_run0 0 0 1 7 (-47875830256823) false = box27686_20_gram582_left := by decide +kernel

def box27686_20_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram582_run0 0 0 1 7 (-47875830256823) true).map Grid.toRows)
def box27686_20_gram582_right : Option (Grid 12) := box27686_20_gram582_rightRows.map Grid.ofRows
theorem box27686_20_gram582_right_eq : splitChild? row27686Orientation.signs box27686_20_gram582_run0 0 0 1 7 (-47875830256823) true = box27686_20_gram582_right := by decide +kernel

def box27686_20_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram582_left.bind (run row27686Orientation.signs 7 0x5371954143a76372a4715471a371))).map Grid.toRows)
def box27686_20_gram583_run0 : Option (Grid 12) := box27686_20_gram583_run0Rows.map Grid.ofRows
theorem box27686_20_gram583_run0_eq : (box27686_20_gram582_left.bind (run row27686Orientation.signs 7 0x5371954143a76372a4715471a371)) = box27686_20_gram583_run0 := by decide +kernel

theorem box27686_20_gram583_run : box27686_20_gram582_left.bind (run row27686Orientation.signs 7 0x5371954143a76372a4715471a371) = box27686_20_gram583_run0 :=
  box27686_20_gram583_run0_eq

def box27686_20_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram583_run0 0 0 1 10 (131240796646853) false).map Grid.toRows)
def box27686_20_gram583_left : Option (Grid 12) := box27686_20_gram583_leftRows.map Grid.ofRows
theorem box27686_20_gram583_left_eq : splitChild? row27686Orientation.signs box27686_20_gram583_run0 0 0 1 10 (131240796646853) false = box27686_20_gram583_left := by decide +kernel

def box27686_20_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram583_run0 0 0 1 10 (131240796646853) true).map Grid.toRows)
def box27686_20_gram583_right : Option (Grid 12) := box27686_20_gram583_rightRows.map Grid.ofRows
theorem box27686_20_gram583_right_eq : splitChild? row27686Orientation.signs box27686_20_gram583_run0 0 0 1 10 (131240796646853) true = box27686_20_gram583_right := by decide +kernel

theorem box27686_20_gram612_run : box27686_20_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram0_right

def box27686_20_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram0_right 0 0 3 7 (112627066529020) false).map Grid.toRows)
def box27686_20_gram612_left : Option (Grid 12) := box27686_20_gram612_leftRows.map Grid.ofRows
theorem box27686_20_gram612_left_eq : splitChild? row27686Orientation.signs box27686_20_gram0_right 0 0 3 7 (112627066529020) false = box27686_20_gram612_left := by decide +kernel

def box27686_20_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram0_right 0 0 3 7 (112627066529020) true).map Grid.toRows)
def box27686_20_gram612_right : Option (Grid 12) := box27686_20_gram612_rightRows.map Grid.ofRows
theorem box27686_20_gram612_right_eq : splitChild? row27686Orientation.signs box27686_20_gram0_right 0 0 3 7 (112627066529020) true = box27686_20_gram612_right := by decide +kernel

theorem box27686_20_gram613_run : box27686_20_gram612_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram612_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram612_left

def box27686_20_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram612_left 0 0 1 7 (-116036339512779) false).map Grid.toRows)
def box27686_20_gram613_left : Option (Grid 12) := box27686_20_gram613_leftRows.map Grid.ofRows
theorem box27686_20_gram613_left_eq : splitChild? row27686Orientation.signs box27686_20_gram612_left 0 0 1 7 (-116036339512779) false = box27686_20_gram613_left := by decide +kernel

def box27686_20_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram612_left 0 0 1 7 (-116036339512779) true).map Grid.toRows)
def box27686_20_gram613_right : Option (Grid 12) := box27686_20_gram613_rightRows.map Grid.ofRows
theorem box27686_20_gram613_right_eq : splitChild? row27686Orientation.signs box27686_20_gram612_left 0 0 1 7 (-116036339512779) true = box27686_20_gram613_right := by decide +kernel

def box27686_20_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram613_left.bind (run row27686Orientation.signs 8 0x21303210213032102130917432717531))).map Grid.toRows)
def box27686_20_gram614_run0 : Option (Grid 12) := box27686_20_gram614_run0Rows.map Grid.ofRows
theorem box27686_20_gram614_run0_eq : (box27686_20_gram613_left.bind (run row27686Orientation.signs 8 0x21303210213032102130917432717531)) = box27686_20_gram614_run0 := by decide +kernel

theorem box27686_20_gram614_run : box27686_20_gram613_left.bind (run row27686Orientation.signs 8 0x21303210213032102130917432717531) = box27686_20_gram614_run0 :=
  box27686_20_gram614_run0_eq

def box27686_20_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram614_run0 0 0 1 10 (116036339512778) false).map Grid.toRows)
def box27686_20_gram614_left : Option (Grid 12) := box27686_20_gram614_leftRows.map Grid.ofRows
theorem box27686_20_gram614_left_eq : splitChild? row27686Orientation.signs box27686_20_gram614_run0 0 0 1 10 (116036339512778) false = box27686_20_gram614_left := by decide +kernel

def box27686_20_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram614_run0 0 0 1 10 (116036339512778) true).map Grid.toRows)
def box27686_20_gram614_right : Option (Grid 12) := box27686_20_gram614_rightRows.map Grid.ofRows
theorem box27686_20_gram614_right_eq : splitChild? row27686Orientation.signs box27686_20_gram614_run0 0 0 1 10 (116036339512778) true = box27686_20_gram614_right := by decide +kernel

theorem box27686_20_gram681_run : box27686_20_gram613_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram613_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram613_right

def box27686_20_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram613_right 0 0 1 10 (116036339512778) false).map Grid.toRows)
def box27686_20_gram681_left : Option (Grid 12) := box27686_20_gram681_leftRows.map Grid.ofRows
theorem box27686_20_gram681_left_eq : splitChild? row27686Orientation.signs box27686_20_gram613_right 0 0 1 10 (116036339512778) false = box27686_20_gram681_left := by decide +kernel

def box27686_20_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram613_right 0 0 1 10 (116036339512778) true).map Grid.toRows)
def box27686_20_gram681_right : Option (Grid 12) := box27686_20_gram681_rightRows.map Grid.ofRows
theorem box27686_20_gram681_right_eq : splitChild? row27686Orientation.signs box27686_20_gram613_right 0 0 1 10 (116036339512778) true = box27686_20_gram681_right := by decide +kernel

theorem box27686_20_gram682_run : box27686_20_gram681_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram681_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram681_left

def box27686_20_gram682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram681_left 0 0 3 7 (65107119712877) false).map Grid.toRows)
def box27686_20_gram682_left : Option (Grid 12) := box27686_20_gram682_leftRows.map Grid.ofRows
theorem box27686_20_gram682_left_eq : splitChild? row27686Orientation.signs box27686_20_gram681_left 0 0 3 7 (65107119712877) false = box27686_20_gram682_left := by decide +kernel

def box27686_20_gram682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram681_left 0 0 3 7 (65107119712877) true).map Grid.toRows)
def box27686_20_gram682_right : Option (Grid 12) := box27686_20_gram682_rightRows.map Grid.ofRows
theorem box27686_20_gram682_right_eq : splitChild? row27686Orientation.signs box27686_20_gram681_left 0 0 3 7 (65107119712877) true = box27686_20_gram682_right := by decide +kernel

theorem box27686_20_gram683_run : box27686_20_gram682_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram682_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram682_left

def box27686_20_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram682_left 0 0 1 7 (-70221029188515) false).map Grid.toRows)
def box27686_20_gram683_left : Option (Grid 12) := box27686_20_gram683_leftRows.map Grid.ofRows
theorem box27686_20_gram683_left_eq : splitChild? row27686Orientation.signs box27686_20_gram682_left 0 0 1 7 (-70221029188515) false = box27686_20_gram683_left := by decide +kernel

def box27686_20_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram682_left 0 0 1 7 (-70221029188515) true).map Grid.toRows)
def box27686_20_gram683_right : Option (Grid 12) := box27686_20_gram683_rightRows.map Grid.ofRows
theorem box27686_20_gram683_right_eq : splitChild? row27686Orientation.signs box27686_20_gram682_left 0 0 1 7 (-70221029188515) true = box27686_20_gram683_right := by decide +kernel

theorem box27686_20_gram747_run : box27686_20_gram683_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram683_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram683_right

def box27686_20_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram683_right 0 0 1 10 (70221029188514) false).map Grid.toRows)
def box27686_20_gram747_left : Option (Grid 12) := box27686_20_gram747_leftRows.map Grid.ofRows
theorem box27686_20_gram747_left_eq : splitChild? row27686Orientation.signs box27686_20_gram683_right 0 0 1 10 (70221029188514) false = box27686_20_gram747_left := by decide +kernel

def box27686_20_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram683_right 0 0 1 10 (70221029188514) true).map Grid.toRows)
def box27686_20_gram747_right : Option (Grid 12) := box27686_20_gram747_rightRows.map Grid.ofRows
theorem box27686_20_gram747_right_eq : splitChild? row27686Orientation.signs box27686_20_gram683_right 0 0 1 10 (70221029188514) true = box27686_20_gram747_right := by decide +kernel

theorem box27686_20_gram748_run : box27686_20_gram747_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram747_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram747_left

def box27686_20_gram748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram747_left 0 0 3 7 (41347146304805) false).map Grid.toRows)
def box27686_20_gram748_left : Option (Grid 12) := box27686_20_gram748_leftRows.map Grid.ofRows
theorem box27686_20_gram748_left_eq : splitChild? row27686Orientation.signs box27686_20_gram747_left 0 0 3 7 (41347146304805) false = box27686_20_gram748_left := by decide +kernel

def box27686_20_gram748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram747_left 0 0 3 7 (41347146304805) true).map Grid.toRows)
def box27686_20_gram748_right : Option (Grid 12) := box27686_20_gram748_rightRows.map Grid.ofRows
theorem box27686_20_gram748_right_eq : splitChild? row27686Orientation.signs box27686_20_gram747_left 0 0 3 7 (41347146304805) true = box27686_20_gram748_right := by decide +kernel

theorem box27686_20_gram775_run : box27686_20_gram747_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram747_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram747_right

def box27686_20_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram747_right 0 0 3 7 (41347146304805) false).map Grid.toRows)
def box27686_20_gram775_left : Option (Grid 12) := box27686_20_gram775_leftRows.map Grid.ofRows
theorem box27686_20_gram775_left_eq : splitChild? row27686Orientation.signs box27686_20_gram747_right 0 0 3 7 (41347146304805) false = box27686_20_gram775_left := by decide +kernel

def box27686_20_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram747_right 0 0 3 7 (41347146304805) true).map Grid.toRows)
def box27686_20_gram775_right : Option (Grid 12) := box27686_20_gram775_rightRows.map Grid.ofRows
theorem box27686_20_gram775_right_eq : splitChild? row27686Orientation.signs box27686_20_gram747_right 0 0 3 7 (41347146304805) true = box27686_20_gram775_right := by decide +kernel

def box27686_20_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram775_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_20_gram776_run0 : Option (Grid 12) := box27686_20_gram776_run0Rows.map Grid.ofRows
theorem box27686_20_gram776_run0_eq : (box27686_20_gram775_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_20_gram776_run0 := by decide +kernel

theorem box27686_20_gram776_run : box27686_20_gram775_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_20_gram776_run0 :=
  box27686_20_gram776_run0_eq

def box27686_20_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram776_run0 0 0 1 7 (-47313374026383) false).map Grid.toRows)
def box27686_20_gram776_left : Option (Grid 12) := box27686_20_gram776_leftRows.map Grid.ofRows
theorem box27686_20_gram776_left_eq : splitChild? row27686Orientation.signs box27686_20_gram776_run0 0 0 1 7 (-47313374026383) false = box27686_20_gram776_left := by decide +kernel

def box27686_20_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram776_run0 0 0 1 7 (-47313374026383) true).map Grid.toRows)
def box27686_20_gram776_right : Option (Grid 12) := box27686_20_gram776_rightRows.map Grid.ofRows
theorem box27686_20_gram776_right_eq : splitChild? row27686Orientation.signs box27686_20_gram776_run0 0 0 1 7 (-47313374026383) true = box27686_20_gram776_right := by decide +kernel

theorem box27686_20_gram803_run : box27686_20_gram775_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram775_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram775_right

def box27686_20_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram775_right 0 0 1 7 (-47313374026383) false).map Grid.toRows)
def box27686_20_gram803_left : Option (Grid 12) := box27686_20_gram803_leftRows.map Grid.ofRows
theorem box27686_20_gram803_left_eq : splitChild? row27686Orientation.signs box27686_20_gram775_right 0 0 1 7 (-47313374026383) false = box27686_20_gram803_left := by decide +kernel

def box27686_20_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram775_right 0 0 1 7 (-47313374026383) true).map Grid.toRows)
def box27686_20_gram803_right : Option (Grid 12) := box27686_20_gram803_rightRows.map Grid.ofRows
theorem box27686_20_gram803_right_eq : splitChild? row27686Orientation.signs box27686_20_gram775_right 0 0 1 7 (-47313374026383) true = box27686_20_gram803_right := by decide +kernel

def box27686_20_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram803_right.bind (run row27686Orientation.signs 1 0x2130))).map Grid.toRows)
def box27686_20_gram819_run0 : Option (Grid 12) := box27686_20_gram819_run0Rows.map Grid.ofRows
theorem box27686_20_gram819_run0_eq : (box27686_20_gram803_right.bind (run row27686Orientation.signs 1 0x2130)) = box27686_20_gram819_run0 := by decide +kernel

theorem box27686_20_gram819_run : box27686_20_gram803_right.bind (run row27686Orientation.signs 1 0x2130) = box27686_20_gram819_run0 :=
  box27686_20_gram819_run0_eq

def box27686_20_gram819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram819_run0 0 0 1 10 (93128684350646) false).map Grid.toRows)
def box27686_20_gram819_left : Option (Grid 12) := box27686_20_gram819_leftRows.map Grid.ofRows
theorem box27686_20_gram819_left_eq : splitChild? row27686Orientation.signs box27686_20_gram819_run0 0 0 1 10 (93128684350646) false = box27686_20_gram819_left := by decide +kernel

def box27686_20_gram819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram819_run0 0 0 1 10 (93128684350646) true).map Grid.toRows)
def box27686_20_gram819_right : Option (Grid 12) := box27686_20_gram819_rightRows.map Grid.ofRows
theorem box27686_20_gram819_right_eq : splitChild? row27686Orientation.signs box27686_20_gram819_run0 0 0 1 10 (93128684350646) true = box27686_20_gram819_right := by decide +kernel

theorem box27686_20_gram842_run : box27686_20_gram682_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram682_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram682_right

def box27686_20_gram842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram682_right 0 0 1 7 (-70221029188515) false).map Grid.toRows)
def box27686_20_gram842_left : Option (Grid 12) := box27686_20_gram842_leftRows.map Grid.ofRows
theorem box27686_20_gram842_left_eq : splitChild? row27686Orientation.signs box27686_20_gram682_right 0 0 1 7 (-70221029188515) false = box27686_20_gram842_left := by decide +kernel

def box27686_20_gram842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram682_right 0 0 1 7 (-70221029188515) true).map Grid.toRows)
def box27686_20_gram842_right : Option (Grid 12) := box27686_20_gram842_rightRows.map Grid.ofRows
theorem box27686_20_gram842_right_eq : splitChild? row27686Orientation.signs box27686_20_gram682_right 0 0 1 7 (-70221029188515) true = box27686_20_gram842_right := by decide +kernel

def box27686_20_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram842_right.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
def box27686_20_gram892_run0 : Option (Grid 12) := box27686_20_gram892_run0Rows.map Grid.ofRows
theorem box27686_20_gram892_run0_eq : (box27686_20_gram842_right.bind (run row27686Orientation.signs 1 0x8471)) = box27686_20_gram892_run0 := by decide +kernel

theorem box27686_20_gram892_run : box27686_20_gram842_right.bind (run row27686Orientation.signs 1 0x8471) = box27686_20_gram892_run0 :=
  box27686_20_gram892_run0_eq

def box27686_20_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram892_run0 0 0 1 10 (70221029188514) false).map Grid.toRows)
def box27686_20_gram892_left : Option (Grid 12) := box27686_20_gram892_leftRows.map Grid.ofRows
theorem box27686_20_gram892_left_eq : splitChild? row27686Orientation.signs box27686_20_gram892_run0 0 0 1 10 (70221029188514) false = box27686_20_gram892_left := by decide +kernel

def box27686_20_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram892_run0 0 0 1 10 (70221029188514) true).map Grid.toRows)
def box27686_20_gram892_right : Option (Grid 12) := box27686_20_gram892_rightRows.map Grid.ofRows
theorem box27686_20_gram892_right_eq : splitChild? row27686Orientation.signs box27686_20_gram892_run0 0 0 1 10 (70221029188514) true = box27686_20_gram892_right := by decide +kernel

theorem box27686_20_gram893_run : box27686_20_gram892_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram892_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram892_left

def box27686_20_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram892_left 0 0 3 7 (88867093120948) false).map Grid.toRows)
def box27686_20_gram893_left : Option (Grid 12) := box27686_20_gram893_leftRows.map Grid.ofRows
theorem box27686_20_gram893_left_eq : splitChild? row27686Orientation.signs box27686_20_gram892_left 0 0 3 7 (88867093120948) false = box27686_20_gram893_left := by decide +kernel

def box27686_20_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram892_left 0 0 3 7 (88867093120948) true).map Grid.toRows)
def box27686_20_gram893_right : Option (Grid 12) := box27686_20_gram893_rightRows.map Grid.ofRows
theorem box27686_20_gram893_right_eq : splitChild? row27686Orientation.signs box27686_20_gram892_left 0 0 3 7 (88867093120948) true = box27686_20_gram893_right := by decide +kernel

theorem box27686_20_gram894_run : box27686_20_gram893_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram893_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram893_left

def box27686_20_gram894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram893_left 0 0 1 7 (-47313374026383) false).map Grid.toRows)
def box27686_20_gram894_left : Option (Grid 12) := box27686_20_gram894_leftRows.map Grid.ofRows
theorem box27686_20_gram894_left_eq : splitChild? row27686Orientation.signs box27686_20_gram893_left 0 0 1 7 (-47313374026383) false = box27686_20_gram894_left := by decide +kernel

def box27686_20_gram894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram893_left 0 0 1 7 (-47313374026383) true).map Grid.toRows)
def box27686_20_gram894_right : Option (Grid 12) := box27686_20_gram894_rightRows.map Grid.ofRows
theorem box27686_20_gram894_right_eq : splitChild? row27686Orientation.signs box27686_20_gram893_left 0 0 1 7 (-47313374026383) true = box27686_20_gram894_right := by decide +kernel

theorem box27686_20_gram896_run : box27686_20_gram894_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram894_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram894_right

def box27686_20_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram894_right 0 0 1 10 (47313374026382) false).map Grid.toRows)
def box27686_20_gram896_left : Option (Grid 12) := box27686_20_gram896_leftRows.map Grid.ofRows
theorem box27686_20_gram896_left_eq : splitChild? row27686Orientation.signs box27686_20_gram894_right 0 0 1 10 (47313374026382) false = box27686_20_gram896_left := by decide +kernel

def box27686_20_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram894_right 0 0 1 10 (47313374026382) true).map Grid.toRows)
def box27686_20_gram896_right : Option (Grid 12) := box27686_20_gram896_rightRows.map Grid.ofRows
theorem box27686_20_gram896_right_eq : splitChild? row27686Orientation.signs box27686_20_gram894_right 0 0 1 10 (47313374026382) true = box27686_20_gram896_right := by decide +kernel

theorem box27686_20_gram921_run : box27686_20_gram893_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram893_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram893_right

def box27686_20_gram921_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram893_right 0 0 1 7 (-47313374026383) false).map Grid.toRows)
def box27686_20_gram921_left : Option (Grid 12) := box27686_20_gram921_leftRows.map Grid.ofRows
theorem box27686_20_gram921_left_eq : splitChild? row27686Orientation.signs box27686_20_gram893_right 0 0 1 7 (-47313374026383) false = box27686_20_gram921_left := by decide +kernel

def box27686_20_gram921_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram893_right 0 0 1 7 (-47313374026383) true).map Grid.toRows)
def box27686_20_gram921_right : Option (Grid 12) := box27686_20_gram921_rightRows.map Grid.ofRows
theorem box27686_20_gram921_right_eq : splitChild? row27686Orientation.signs box27686_20_gram893_right 0 0 1 7 (-47313374026383) true = box27686_20_gram921_right := by decide +kernel

theorem box27686_20_gram923_run : box27686_20_gram921_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram921_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram921_right

def box27686_20_gram923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram921_right 0 0 1 10 (47313374026382) false).map Grid.toRows)
def box27686_20_gram923_left : Option (Grid 12) := box27686_20_gram923_leftRows.map Grid.ofRows
theorem box27686_20_gram923_left_eq : splitChild? row27686Orientation.signs box27686_20_gram921_right 0 0 1 10 (47313374026382) false = box27686_20_gram923_left := by decide +kernel

def box27686_20_gram923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram921_right 0 0 1 10 (47313374026382) true).map Grid.toRows)
def box27686_20_gram923_right : Option (Grid 12) := box27686_20_gram923_rightRows.map Grid.ofRows
theorem box27686_20_gram923_right_eq : splitChild? row27686Orientation.signs box27686_20_gram921_right 0 0 1 10 (47313374026382) true = box27686_20_gram923_right := by decide +kernel

theorem box27686_20_gram933_run : box27686_20_gram923_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram923_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram923_right

def box27686_20_gram933_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram923_right 0 0 3 7 (100747079824984) false).map Grid.toRows)
def box27686_20_gram933_left : Option (Grid 12) := box27686_20_gram933_leftRows.map Grid.ofRows
theorem box27686_20_gram933_left_eq : splitChild? row27686Orientation.signs box27686_20_gram923_right 0 0 3 7 (100747079824984) false = box27686_20_gram933_left := by decide +kernel

def box27686_20_gram933_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram923_right 0 0 3 7 (100747079824984) true).map Grid.toRows)
def box27686_20_gram933_right : Option (Grid 12) := box27686_20_gram933_rightRows.map Grid.ofRows
theorem box27686_20_gram933_right_eq : splitChild? row27686Orientation.signs box27686_20_gram923_right 0 0 3 7 (100747079824984) true = box27686_20_gram933_right := by decide +kernel

theorem box27686_20_gram956_run : box27686_20_gram892_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram892_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram892_right

def box27686_20_gram956_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram892_right 0 0 3 7 (88867093120948) false).map Grid.toRows)
def box27686_20_gram956_left : Option (Grid 12) := box27686_20_gram956_leftRows.map Grid.ofRows
theorem box27686_20_gram956_left_eq : splitChild? row27686Orientation.signs box27686_20_gram892_right 0 0 3 7 (88867093120948) false = box27686_20_gram956_left := by decide +kernel

def box27686_20_gram956_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram892_right 0 0 3 7 (88867093120948) true).map Grid.toRows)
def box27686_20_gram956_right : Option (Grid 12) := box27686_20_gram956_rightRows.map Grid.ofRows
theorem box27686_20_gram956_right_eq : splitChild? row27686Orientation.signs box27686_20_gram892_right 0 0 3 7 (88867093120948) true = box27686_20_gram956_right := by decide +kernel

theorem box27686_20_gram957_run : box27686_20_gram956_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram956_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram956_left

def box27686_20_gram957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram956_left 0 0 1 7 (-47313374026383) false).map Grid.toRows)
def box27686_20_gram957_left : Option (Grid 12) := box27686_20_gram957_leftRows.map Grid.ofRows
theorem box27686_20_gram957_left_eq : splitChild? row27686Orientation.signs box27686_20_gram956_left 0 0 1 7 (-47313374026383) false = box27686_20_gram957_left := by decide +kernel

def box27686_20_gram957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram956_left 0 0 1 7 (-47313374026383) true).map Grid.toRows)
def box27686_20_gram957_right : Option (Grid 12) := box27686_20_gram957_rightRows.map Grid.ofRows
theorem box27686_20_gram957_right_eq : splitChild? row27686Orientation.signs box27686_20_gram956_left 0 0 1 7 (-47313374026383) true = box27686_20_gram957_right := by decide +kernel

theorem box27686_20_gram971_run : box27686_20_gram957_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram957_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram957_right

def box27686_20_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram957_right 0 0 1 10 (93128684350646) false).map Grid.toRows)
def box27686_20_gram971_left : Option (Grid 12) := box27686_20_gram971_leftRows.map Grid.ofRows
theorem box27686_20_gram971_left_eq : splitChild? row27686Orientation.signs box27686_20_gram957_right 0 0 1 10 (93128684350646) false = box27686_20_gram971_left := by decide +kernel

def box27686_20_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram957_right 0 0 1 10 (93128684350646) true).map Grid.toRows)
def box27686_20_gram971_right : Option (Grid 12) := box27686_20_gram971_rightRows.map Grid.ofRows
theorem box27686_20_gram971_right_eq : splitChild? row27686Orientation.signs box27686_20_gram957_right 0 0 1 10 (93128684350646) true = box27686_20_gram971_right := by decide +kernel

theorem box27686_20_gram972_run : box27686_20_gram971_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram971_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram971_left

def box27686_20_gram972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram971_left 0 0 3 7 (76987106416912) false).map Grid.toRows)
def box27686_20_gram972_left : Option (Grid 12) := box27686_20_gram972_leftRows.map Grid.ofRows
theorem box27686_20_gram972_left_eq : splitChild? row27686Orientation.signs box27686_20_gram971_left 0 0 3 7 (76987106416912) false = box27686_20_gram972_left := by decide +kernel

def box27686_20_gram972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram971_left 0 0 3 7 (76987106416912) true).map Grid.toRows)
def box27686_20_gram972_right : Option (Grid 12) := box27686_20_gram972_rightRows.map Grid.ofRows
theorem box27686_20_gram972_right_eq : splitChild? row27686Orientation.signs box27686_20_gram971_left 0 0 3 7 (76987106416912) true = box27686_20_gram972_right := by decide +kernel

theorem box27686_20_gram991_run : box27686_20_gram971_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram971_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram971_right

def box27686_20_gram991_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram971_right 0 0 3 7 (76987106416912) false).map Grid.toRows)
def box27686_20_gram991_left : Option (Grid 12) := box27686_20_gram991_leftRows.map Grid.ofRows
theorem box27686_20_gram991_left_eq : splitChild? row27686Orientation.signs box27686_20_gram971_right 0 0 3 7 (76987106416912) false = box27686_20_gram991_left := by decide +kernel

def box27686_20_gram991_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram971_right 0 0 3 7 (76987106416912) true).map Grid.toRows)
def box27686_20_gram991_right : Option (Grid 12) := box27686_20_gram991_rightRows.map Grid.ofRows
theorem box27686_20_gram991_right_eq : splitChild? row27686Orientation.signs box27686_20_gram971_right 0 0 3 7 (76987106416912) true = box27686_20_gram991_right := by decide +kernel

theorem box27686_20_gram1022_run : box27686_20_gram956_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram956_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram956_right

def box27686_20_gram1022_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram956_right 0 0 1 7 (-47313374026383) false).map Grid.toRows)
def box27686_20_gram1022_left : Option (Grid 12) := box27686_20_gram1022_leftRows.map Grid.ofRows
theorem box27686_20_gram1022_left_eq : splitChild? row27686Orientation.signs box27686_20_gram956_right 0 0 1 7 (-47313374026383) false = box27686_20_gram1022_left := by decide +kernel

def box27686_20_gram1022_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram956_right 0 0 1 7 (-47313374026383) true).map Grid.toRows)
def box27686_20_gram1022_right : Option (Grid 12) := box27686_20_gram1022_rightRows.map Grid.ofRows
theorem box27686_20_gram1022_right_eq : splitChild? row27686Orientation.signs box27686_20_gram956_right 0 0 1 7 (-47313374026383) true = box27686_20_gram1022_right := by decide +kernel

theorem box27686_20_gram1040_run : box27686_20_gram1022_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1022_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1022_right

def box27686_20_gram1040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1022_right 0 0 1 10 (93128684350646) false).map Grid.toRows)
def box27686_20_gram1040_left : Option (Grid 12) := box27686_20_gram1040_leftRows.map Grid.ofRows
theorem box27686_20_gram1040_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1022_right 0 0 1 10 (93128684350646) false = box27686_20_gram1040_left := by decide +kernel

def box27686_20_gram1040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1022_right 0 0 1 10 (93128684350646) true).map Grid.toRows)
def box27686_20_gram1040_right : Option (Grid 12) := box27686_20_gram1040_rightRows.map Grid.ofRows
theorem box27686_20_gram1040_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1022_right 0 0 1 10 (93128684350646) true = box27686_20_gram1040_right := by decide +kernel

def box27686_20_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1040_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
def box27686_20_gram1041_run0 : Option (Grid 12) := box27686_20_gram1041_run0Rows.map Grid.ofRows
theorem box27686_20_gram1041_run0_eq : (box27686_20_gram1040_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_20_gram1041_run0 := by decide +kernel

theorem box27686_20_gram1041_run : box27686_20_gram1040_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_20_gram1041_run0 :=
  box27686_20_gram1041_run0_eq

def box27686_20_gram1041_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1041_run0 0 0 3 7 (100747079824984) false).map Grid.toRows)
def box27686_20_gram1041_left : Option (Grid 12) := box27686_20_gram1041_leftRows.map Grid.ofRows
theorem box27686_20_gram1041_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1041_run0 0 0 3 7 (100747079824984) false = box27686_20_gram1041_left := by decide +kernel

def box27686_20_gram1041_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1041_run0 0 0 3 7 (100747079824984) true).map Grid.toRows)
def box27686_20_gram1041_right : Option (Grid 12) := box27686_20_gram1041_rightRows.map Grid.ofRows
theorem box27686_20_gram1041_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1041_run0 0 0 3 7 (100747079824984) true = box27686_20_gram1041_right := by decide +kernel

def box27686_20_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1041_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_20_gram1057_run0 : Option (Grid 12) := box27686_20_gram1057_run0Rows.map Grid.ofRows
theorem box27686_20_gram1057_run0_eq : (box27686_20_gram1041_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_20_gram1057_run0 := by decide +kernel

theorem box27686_20_gram1057_run : box27686_20_gram1041_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_20_gram1057_run0 :=
  box27686_20_gram1057_run0_eq

def box27686_20_gram1057_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1057_run0 0 0 1 7 (-35859546445317) false).map Grid.toRows)
def box27686_20_gram1057_left : Option (Grid 12) := box27686_20_gram1057_leftRows.map Grid.ofRows
theorem box27686_20_gram1057_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1057_run0 0 0 1 7 (-35859546445317) false = box27686_20_gram1057_left := by decide +kernel

def box27686_20_gram1057_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1057_run0 0 0 1 7 (-35859546445317) true).map Grid.toRows)
def box27686_20_gram1057_right : Option (Grid 12) := box27686_20_gram1057_rightRows.map Grid.ofRows
theorem box27686_20_gram1057_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1057_run0 0 0 1 7 (-35859546445317) true = box27686_20_gram1057_right := by decide +kernel

theorem box27686_20_gram1078_run : box27686_20_gram1040_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1040_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1040_right

def box27686_20_gram1078_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1040_right 0 0 3 7 (100747079824984) false).map Grid.toRows)
def box27686_20_gram1078_left : Option (Grid 12) := box27686_20_gram1078_leftRows.map Grid.ofRows
theorem box27686_20_gram1078_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1040_right 0 0 3 7 (100747079824984) false = box27686_20_gram1078_left := by decide +kernel

def box27686_20_gram1078_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1040_right 0 0 3 7 (100747079824984) true).map Grid.toRows)
def box27686_20_gram1078_right : Option (Grid 12) := box27686_20_gram1078_rightRows.map Grid.ofRows
theorem box27686_20_gram1078_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1040_right 0 0 3 7 (100747079824984) true = box27686_20_gram1078_right := by decide +kernel

def box27686_20_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1078_left.bind (run row27686Orientation.signs 5 0x9230327087a3a3717031))).map Grid.toRows)
def box27686_20_gram1079_run0 : Option (Grid 12) := box27686_20_gram1079_run0Rows.map Grid.ofRows
theorem box27686_20_gram1079_run0_eq : (box27686_20_gram1078_left.bind (run row27686Orientation.signs 5 0x9230327087a3a3717031)) = box27686_20_gram1079_run0 := by decide +kernel

theorem box27686_20_gram1079_run : box27686_20_gram1078_left.bind (run row27686Orientation.signs 5 0x9230327087a3a3717031) = box27686_20_gram1079_run0 :=
  box27686_20_gram1079_run0_eq

def box27686_20_gram1079_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1079_run0 0 0 1 7 (-35859546445317) false).map Grid.toRows)
def box27686_20_gram1079_left : Option (Grid 12) := box27686_20_gram1079_leftRows.map Grid.ofRows
theorem box27686_20_gram1079_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1079_run0 0 0 1 7 (-35859546445317) false = box27686_20_gram1079_left := by decide +kernel

def box27686_20_gram1079_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1079_run0 0 0 1 7 (-35859546445317) true).map Grid.toRows)
def box27686_20_gram1079_right : Option (Grid 12) := box27686_20_gram1079_rightRows.map Grid.ofRows
theorem box27686_20_gram1079_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1079_run0 0 0 1 7 (-35859546445317) true = box27686_20_gram1079_right := by decide +kernel

def box27686_20_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1078_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_20_gram1104_run0 : Option (Grid 12) := box27686_20_gram1104_run0Rows.map Grid.ofRows
theorem box27686_20_gram1104_run0_eq : (box27686_20_gram1078_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_20_gram1104_run0 := by decide +kernel

theorem box27686_20_gram1104_run : box27686_20_gram1078_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_20_gram1104_run0 :=
  box27686_20_gram1104_run0_eq

def box27686_20_gram1104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1104_run0 0 0 1 7 (-35859546445317) false).map Grid.toRows)
def box27686_20_gram1104_left : Option (Grid 12) := box27686_20_gram1104_leftRows.map Grid.ofRows
theorem box27686_20_gram1104_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1104_run0 0 0 1 7 (-35859546445317) false = box27686_20_gram1104_left := by decide +kernel

def box27686_20_gram1104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1104_run0 0 0 1 7 (-35859546445317) true).map Grid.toRows)
def box27686_20_gram1104_right : Option (Grid 12) := box27686_20_gram1104_rightRows.map Grid.ofRows
theorem box27686_20_gram1104_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1104_run0 0 0 1 7 (-35859546445317) true = box27686_20_gram1104_right := by decide +kernel

theorem box27686_20_gram1129_run : box27686_20_gram681_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram681_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram681_right

def box27686_20_gram1129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram681_right 0 0 3 7 (65107119712877) false).map Grid.toRows)
def box27686_20_gram1129_left : Option (Grid 12) := box27686_20_gram1129_leftRows.map Grid.ofRows
theorem box27686_20_gram1129_left_eq : splitChild? row27686Orientation.signs box27686_20_gram681_right 0 0 3 7 (65107119712877) false = box27686_20_gram1129_left := by decide +kernel

def box27686_20_gram1129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram681_right 0 0 3 7 (65107119712877) true).map Grid.toRows)
def box27686_20_gram1129_right : Option (Grid 12) := box27686_20_gram1129_rightRows.map Grid.ofRows
theorem box27686_20_gram1129_right_eq : splitChild? row27686Orientation.signs box27686_20_gram681_right 0 0 3 7 (65107119712877) true = box27686_20_gram1129_right := by decide +kernel

theorem box27686_20_gram1130_run : box27686_20_gram1129_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1129_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1129_left

def box27686_20_gram1130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1129_left 0 0 1 7 (-70221029188515) false).map Grid.toRows)
def box27686_20_gram1130_left : Option (Grid 12) := box27686_20_gram1130_leftRows.map Grid.ofRows
theorem box27686_20_gram1130_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1129_left 0 0 1 7 (-70221029188515) false = box27686_20_gram1130_left := by decide +kernel

def box27686_20_gram1130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1129_left 0 0 1 7 (-70221029188515) true).map Grid.toRows)
def box27686_20_gram1130_right : Option (Grid 12) := box27686_20_gram1130_rightRows.map Grid.ofRows
theorem box27686_20_gram1130_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1129_left 0 0 1 7 (-70221029188515) true = box27686_20_gram1130_right := by decide +kernel

theorem box27686_20_gram1131_run : box27686_20_gram1130_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1130_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1130_left

def box27686_20_gram1131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1130_left 0 0 1 10 (161851649837042) false).map Grid.toRows)
def box27686_20_gram1131_left : Option (Grid 12) := box27686_20_gram1131_leftRows.map Grid.ofRows
theorem box27686_20_gram1131_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1130_left 0 0 1 10 (161851649837042) false = box27686_20_gram1131_left := by decide +kernel

def box27686_20_gram1131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1130_left 0 0 1 10 (161851649837042) true).map Grid.toRows)
def box27686_20_gram1131_right : Option (Grid 12) := box27686_20_gram1131_rightRows.map Grid.ofRows
theorem box27686_20_gram1131_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1130_left 0 0 1 10 (161851649837042) true = box27686_20_gram1131_right := by decide +kernel

def box27686_20_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1131_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_20_gram1132_run0 : Option (Grid 12) := box27686_20_gram1132_run0Rows.map Grid.ofRows
theorem box27686_20_gram1132_run0_eq : (box27686_20_gram1131_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_20_gram1132_run0 := by decide +kernel

theorem box27686_20_gram1132_run : box27686_20_gram1131_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_20_gram1132_run0 :=
  box27686_20_gram1132_run0_eq

def box27686_20_gram1132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1132_run0 0 0 3 7 (41347146304805) false).map Grid.toRows)
def box27686_20_gram1132_left : Option (Grid 12) := box27686_20_gram1132_leftRows.map Grid.ofRows
theorem box27686_20_gram1132_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1132_run0 0 0 3 7 (41347146304805) false = box27686_20_gram1132_left := by decide +kernel

def box27686_20_gram1132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1132_run0 0 0 3 7 (41347146304805) true).map Grid.toRows)
def box27686_20_gram1132_right : Option (Grid 12) := box27686_20_gram1132_rightRows.map Grid.ofRows
theorem box27686_20_gram1132_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1132_run0 0 0 3 7 (41347146304805) true = box27686_20_gram1132_right := by decide +kernel

theorem box27686_20_gram1133_run : box27686_20_gram1132_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1132_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1132_left

def box27686_20_gram1133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1132_left 0 0 1 7 (-93128684350647) false).map Grid.toRows)
def box27686_20_gram1133_left : Option (Grid 12) := box27686_20_gram1133_leftRows.map Grid.ofRows
theorem box27686_20_gram1133_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1132_left 0 0 1 7 (-93128684350647) false = box27686_20_gram1133_left := by decide +kernel

def box27686_20_gram1133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1132_left 0 0 1 7 (-93128684350647) true).map Grid.toRows)
def box27686_20_gram1133_right : Option (Grid 12) := box27686_20_gram1133_rightRows.map Grid.ofRows
theorem box27686_20_gram1133_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1132_left 0 0 1 7 (-93128684350647) true = box27686_20_gram1133_right := by decide +kernel

def box27686_20_gram1163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1133_right.bind (run row27686Orientation.signs 8 0x923095413270437575a1a47154717031))).map Grid.toRows)
def box27686_20_gram1163_run0 : Option (Grid 12) := box27686_20_gram1163_run0Rows.map Grid.ofRows
theorem box27686_20_gram1163_run0_eq : (box27686_20_gram1133_right.bind (run row27686Orientation.signs 8 0x923095413270437575a1a47154717031)) = box27686_20_gram1163_run0 := by decide +kernel

theorem box27686_20_gram1163_run : box27686_20_gram1133_right.bind (run row27686Orientation.signs 8 0x923095413270437575a1a47154717031) = box27686_20_gram1163_run0 :=
  box27686_20_gram1163_run0_eq

def box27686_20_gram1163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1163_run0 0 0 1 10 (138943994674910) false).map Grid.toRows)
def box27686_20_gram1163_left : Option (Grid 12) := box27686_20_gram1163_leftRows.map Grid.ofRows
theorem box27686_20_gram1163_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1163_run0 0 0 1 10 (138943994674910) false = box27686_20_gram1163_left := by decide +kernel

def box27686_20_gram1163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1163_run0 0 0 1 10 (138943994674910) true).map Grid.toRows)
def box27686_20_gram1163_right : Option (Grid 12) := box27686_20_gram1163_rightRows.map Grid.ofRows
theorem box27686_20_gram1163_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1163_run0 0 0 1 10 (138943994674910) true = box27686_20_gram1163_right := by decide +kernel

def box27686_20_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1163_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_20_gram1179_run0 : Option (Grid 12) := box27686_20_gram1179_run0Rows.map Grid.ofRows
theorem box27686_20_gram1179_run0_eq : (box27686_20_gram1163_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_20_gram1179_run0 := by decide +kernel

theorem box27686_20_gram1179_run : box27686_20_gram1163_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_20_gram1179_run0 :=
  box27686_20_gram1179_run0_eq

def box27686_20_gram1179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1179_run0 0 0 3 7 (29467159600769) false).map Grid.toRows)
def box27686_20_gram1179_left : Option (Grid 12) := box27686_20_gram1179_leftRows.map Grid.ofRows
theorem box27686_20_gram1179_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1179_run0 0 0 3 7 (29467159600769) false = box27686_20_gram1179_left := by decide +kernel

def box27686_20_gram1179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1179_run0 0 0 3 7 (29467159600769) true).map Grid.toRows)
def box27686_20_gram1179_right : Option (Grid 12) := box27686_20_gram1179_rightRows.map Grid.ofRows
theorem box27686_20_gram1179_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1179_run0 0 0 3 7 (29467159600769) true = box27686_20_gram1179_right := by decide +kernel

theorem box27686_20_gram1206_run : box27686_20_gram1132_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1132_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1132_right

def box27686_20_gram1206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1132_right 0 0 1 7 (-93128684350647) false).map Grid.toRows)
def box27686_20_gram1206_left : Option (Grid 12) := box27686_20_gram1206_leftRows.map Grid.ofRows
theorem box27686_20_gram1206_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1132_right 0 0 1 7 (-93128684350647) false = box27686_20_gram1206_left := by decide +kernel

def box27686_20_gram1206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1132_right 0 0 1 7 (-93128684350647) true).map Grid.toRows)
def box27686_20_gram1206_right : Option (Grid 12) := box27686_20_gram1206_rightRows.map Grid.ofRows
theorem box27686_20_gram1206_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1132_right 0 0 1 7 (-93128684350647) true = box27686_20_gram1206_right := by decide +kernel

def box27686_20_gram1226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1206_right.bind (run row27686Orientation.signs 6 0x954143a7a4715471a3717031))).map Grid.toRows)
def box27686_20_gram1226_run0 : Option (Grid 12) := box27686_20_gram1226_run0Rows.map Grid.ofRows
theorem box27686_20_gram1226_run0_eq : (box27686_20_gram1206_right.bind (run row27686Orientation.signs 6 0x954143a7a4715471a3717031)) = box27686_20_gram1226_run0 := by decide +kernel

theorem box27686_20_gram1226_run : box27686_20_gram1206_right.bind (run row27686Orientation.signs 6 0x954143a7a4715471a3717031) = box27686_20_gram1226_run0 :=
  box27686_20_gram1226_run0_eq

def box27686_20_gram1226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1226_run0 0 0 1 10 (138943994674910) false).map Grid.toRows)
def box27686_20_gram1226_left : Option (Grid 12) := box27686_20_gram1226_leftRows.map Grid.ofRows
theorem box27686_20_gram1226_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1226_run0 0 0 1 10 (138943994674910) false = box27686_20_gram1226_left := by decide +kernel

def box27686_20_gram1226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1226_run0 0 0 1 10 (138943994674910) true).map Grid.toRows)
def box27686_20_gram1226_right : Option (Grid 12) := box27686_20_gram1226_rightRows.map Grid.ofRows
theorem box27686_20_gram1226_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1226_run0 0 0 1 10 (138943994674910) true = box27686_20_gram1226_right := by decide +kernel

theorem box27686_20_gram1242_run : box27686_20_gram1226_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1226_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1226_right

def box27686_20_gram1242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1226_right 0 0 3 7 (53227133008841) false).map Grid.toRows)
def box27686_20_gram1242_left : Option (Grid 12) := box27686_20_gram1242_leftRows.map Grid.ofRows
theorem box27686_20_gram1242_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1226_right 0 0 3 7 (53227133008841) false = box27686_20_gram1242_left := by decide +kernel

def box27686_20_gram1242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1226_right 0 0 3 7 (53227133008841) true).map Grid.toRows)
def box27686_20_gram1242_right : Option (Grid 12) := box27686_20_gram1242_rightRows.map Grid.ofRows
theorem box27686_20_gram1242_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1226_right 0 0 3 7 (53227133008841) true = box27686_20_gram1242_right := by decide +kernel

def box27686_20_gram1267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1131_right.bind (run row27686Orientation.signs 1 0xa351))).map Grid.toRows)
def box27686_20_gram1267_run0 : Option (Grid 12) := box27686_20_gram1267_run0Rows.map Grid.ofRows
theorem box27686_20_gram1267_run0_eq : (box27686_20_gram1131_right.bind (run row27686Orientation.signs 1 0xa351)) = box27686_20_gram1267_run0 := by decide +kernel

theorem box27686_20_gram1267_run : box27686_20_gram1131_right.bind (run row27686Orientation.signs 1 0xa351) = box27686_20_gram1267_run0 :=
  box27686_20_gram1267_run0_eq

def box27686_20_gram1267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1267_run0 0 0 3 7 (41347146304805) false).map Grid.toRows)
def box27686_20_gram1267_left : Option (Grid 12) := box27686_20_gram1267_leftRows.map Grid.ofRows
theorem box27686_20_gram1267_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1267_run0 0 0 3 7 (41347146304805) false = box27686_20_gram1267_left := by decide +kernel

def box27686_20_gram1267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1267_run0 0 0 3 7 (41347146304805) true).map Grid.toRows)
def box27686_20_gram1267_right : Option (Grid 12) := box27686_20_gram1267_rightRows.map Grid.ofRows
theorem box27686_20_gram1267_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1267_run0 0 0 3 7 (41347146304805) true = box27686_20_gram1267_right := by decide +kernel

theorem box27686_20_gram1268_run : box27686_20_gram1267_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1267_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1267_left

def box27686_20_gram1268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1267_left 0 0 1 10 (184759304999174) false).map Grid.toRows)
def box27686_20_gram1268_left : Option (Grid 12) := box27686_20_gram1268_leftRows.map Grid.ofRows
theorem box27686_20_gram1268_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1267_left 0 0 1 10 (184759304999174) false = box27686_20_gram1268_left := by decide +kernel

def box27686_20_gram1268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1267_left 0 0 1 10 (184759304999174) true).map Grid.toRows)
def box27686_20_gram1268_right : Option (Grid 12) := box27686_20_gram1268_rightRows.map Grid.ofRows
theorem box27686_20_gram1268_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1267_left 0 0 1 10 (184759304999174) true = box27686_20_gram1268_right := by decide +kernel

def box27686_20_gram1269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1268_left.bind (run row27686Orientation.signs 3 0x43a782a1a471))).map Grid.toRows)
def box27686_20_gram1269_run0 : Option (Grid 12) := box27686_20_gram1269_run0Rows.map Grid.ofRows
theorem box27686_20_gram1269_run0_eq : (box27686_20_gram1268_left.bind (run row27686Orientation.signs 3 0x43a782a1a471)) = box27686_20_gram1269_run0 := by decide +kernel

theorem box27686_20_gram1269_run : box27686_20_gram1268_left.bind (run row27686Orientation.signs 3 0x43a782a1a471) = box27686_20_gram1269_run0 :=
  box27686_20_gram1269_run0_eq

def box27686_20_gram1269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1269_run0 0 0 1 7 (-93128684350647) false).map Grid.toRows)
def box27686_20_gram1269_left : Option (Grid 12) := box27686_20_gram1269_leftRows.map Grid.ofRows
theorem box27686_20_gram1269_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1269_run0 0 0 1 7 (-93128684350647) false = box27686_20_gram1269_left := by decide +kernel

def box27686_20_gram1269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1269_run0 0 0 1 7 (-93128684350647) true).map Grid.toRows)
def box27686_20_gram1269_right : Option (Grid 12) := box27686_20_gram1269_rightRows.map Grid.ofRows
theorem box27686_20_gram1269_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1269_run0 0 0 1 7 (-93128684350647) true = box27686_20_gram1269_right := by decide +kernel

theorem box27686_20_gram1310_run : box27686_20_gram1130_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1130_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1130_right

def box27686_20_gram1310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1130_right 0 0 1 10 (161085778056765) false).map Grid.toRows)
def box27686_20_gram1310_left : Option (Grid 12) := box27686_20_gram1310_leftRows.map Grid.ofRows
theorem box27686_20_gram1310_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1130_right 0 0 1 10 (161085778056765) false = box27686_20_gram1310_left := by decide +kernel

def box27686_20_gram1310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1130_right 0 0 1 10 (161085778056765) true).map Grid.toRows)
def box27686_20_gram1310_right : Option (Grid 12) := box27686_20_gram1310_rightRows.map Grid.ofRows
theorem box27686_20_gram1310_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1130_right 0 0 1 10 (161085778056765) true = box27686_20_gram1310_right := by decide +kernel

theorem box27686_20_gram1311_run : box27686_20_gram1310_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1310_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1310_left

def box27686_20_gram1311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1310_left 0 0 3 7 (41347146304805) false).map Grid.toRows)
def box27686_20_gram1311_left : Option (Grid 12) := box27686_20_gram1311_leftRows.map Grid.ofRows
theorem box27686_20_gram1311_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1310_left 0 0 3 7 (41347146304805) false = box27686_20_gram1311_left := by decide +kernel

def box27686_20_gram1311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1310_left 0 0 3 7 (41347146304805) true).map Grid.toRows)
def box27686_20_gram1311_right : Option (Grid 12) := box27686_20_gram1311_rightRows.map Grid.ofRows
theorem box27686_20_gram1311_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1310_left 0 0 3 7 (41347146304805) true = box27686_20_gram1311_right := by decide +kernel

def box27686_20_gram1312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1311_left.bind (run row27686Orientation.signs 3 0x327070327031))).map Grid.toRows)
def box27686_20_gram1312_run0 : Option (Grid 12) := box27686_20_gram1312_run0Rows.map Grid.ofRows
theorem box27686_20_gram1312_run0_eq : (box27686_20_gram1311_left.bind (run row27686Orientation.signs 3 0x327070327031)) = box27686_20_gram1312_run0 := by decide +kernel

theorem box27686_20_gram1312_run : box27686_20_gram1311_left.bind (run row27686Orientation.signs 3 0x327070327031) = box27686_20_gram1312_run0 :=
  box27686_20_gram1312_run0_eq

def box27686_20_gram1312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1312_run0 0 0 1 7 (-47313374026383) false).map Grid.toRows)
def box27686_20_gram1312_left : Option (Grid 12) := box27686_20_gram1312_leftRows.map Grid.ofRows
theorem box27686_20_gram1312_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1312_run0 0 0 1 7 (-47313374026383) false = box27686_20_gram1312_left := by decide +kernel

def box27686_20_gram1312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1312_run0 0 0 1 7 (-47313374026383) true).map Grid.toRows)
def box27686_20_gram1312_right : Option (Grid 12) := box27686_20_gram1312_rightRows.map Grid.ofRows
theorem box27686_20_gram1312_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1312_run0 0 0 1 7 (-47313374026383) true = box27686_20_gram1312_right := by decide +kernel

def box27686_20_gram1313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1312_left.bind (run row27686Orientation.signs 5 0x217332102173a3712130))).map Grid.toRows)
def box27686_20_gram1313_run0 : Option (Grid 12) := box27686_20_gram1313_run0Rows.map Grid.ofRows
theorem box27686_20_gram1313_run0_eq : (box27686_20_gram1312_left.bind (run row27686Orientation.signs 5 0x217332102173a3712130)) = box27686_20_gram1313_run0 := by decide +kernel

theorem box27686_20_gram1313_run : box27686_20_gram1312_left.bind (run row27686Orientation.signs 5 0x217332102173a3712130) = box27686_20_gram1313_run0 :=
  box27686_20_gram1313_run0_eq

def box27686_20_gram1313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1313_run0 0 0 1 10 (138561058784771) false).map Grid.toRows)
def box27686_20_gram1313_left : Option (Grid 12) := box27686_20_gram1313_leftRows.map Grid.ofRows
theorem box27686_20_gram1313_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1313_run0 0 0 1 10 (138561058784771) false = box27686_20_gram1313_left := by decide +kernel

def box27686_20_gram1313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1313_run0 0 0 1 10 (138561058784771) true).map Grid.toRows)
def box27686_20_gram1313_right : Option (Grid 12) := box27686_20_gram1313_rightRows.map Grid.ofRows
theorem box27686_20_gram1313_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1313_run0 0 0 1 10 (138561058784771) true = box27686_20_gram1313_right := by decide +kernel

def box27686_20_gram1314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1313_left.bind (run row27686Orientation.signs 4 0x954143a754a1a471))).map Grid.toRows)
def box27686_20_gram1314_run0 : Option (Grid 12) := box27686_20_gram1314_run0Rows.map Grid.ofRows
theorem box27686_20_gram1314_run0_eq : (box27686_20_gram1313_left.bind (run row27686Orientation.signs 4 0x954143a754a1a471)) = box27686_20_gram1314_run0 := by decide +kernel

theorem box27686_20_gram1314_run : box27686_20_gram1313_left.bind (run row27686Orientation.signs 4 0x954143a754a1a471) = box27686_20_gram1314_run0 :=
  box27686_20_gram1314_run0_eq

def box27686_20_gram1314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1314_run0 0 0 3 7 (29467159600769) false).map Grid.toRows)
def box27686_20_gram1314_left : Option (Grid 12) := box27686_20_gram1314_leftRows.map Grid.ofRows
theorem box27686_20_gram1314_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1314_run0 0 0 3 7 (29467159600769) false = box27686_20_gram1314_left := by decide +kernel

def box27686_20_gram1314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1314_run0 0 0 3 7 (29467159600769) true).map Grid.toRows)
def box27686_20_gram1314_right : Option (Grid 12) := box27686_20_gram1314_rightRows.map Grid.ofRows
theorem box27686_20_gram1314_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1314_run0 0 0 3 7 (29467159600769) true = box27686_20_gram1314_right := by decide +kernel

def box27686_20_gram1335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1313_right.bind (run row27686Orientation.signs 11 0x9230213032102173213032102173a471a93121303210))).map Grid.toRows)
def box27686_20_gram1335_run0 : Option (Grid 12) := box27686_20_gram1335_run0Rows.map Grid.ofRows
theorem box27686_20_gram1335_run0_eq : (box27686_20_gram1313_right.bind (run row27686Orientation.signs 11 0x9230213032102173213032102173a471a93121303210)) = box27686_20_gram1335_run0 := by decide +kernel

theorem box27686_20_gram1335_run : box27686_20_gram1313_right.bind (run row27686Orientation.signs 11 0x9230213032102173213032102173a471a93121303210) = box27686_20_gram1335_run0 :=
  box27686_20_gram1335_run0_eq

def box27686_20_gram1335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1335_run0 0 0 3 7 (29467159600769) false).map Grid.toRows)
def box27686_20_gram1335_left : Option (Grid 12) := box27686_20_gram1335_leftRows.map Grid.ofRows
theorem box27686_20_gram1335_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1335_run0 0 0 3 7 (29467159600769) false = box27686_20_gram1335_left := by decide +kernel

def box27686_20_gram1335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1335_run0 0 0 3 7 (29467159600769) true).map Grid.toRows)
def box27686_20_gram1335_right : Option (Grid 12) := box27686_20_gram1335_rightRows.map Grid.ofRows
theorem box27686_20_gram1335_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1335_run0 0 0 3 7 (29467159600769) true = box27686_20_gram1335_right := by decide +kernel

def box27686_20_gram1356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1312_right.bind (run row27686Orientation.signs 32 0x217332102130321061a52173a6537653635253712130321075a35273217353712130321075a321736372537192302130321075a32173537121303210217375a1a3712130))).map Grid.toRows)
def box27686_20_gram1356_run0 : Option (Grid 12) := box27686_20_gram1356_run0Rows.map Grid.ofRows
theorem box27686_20_gram1356_run0_eq : (box27686_20_gram1312_right.bind (run row27686Orientation.signs 32 0x217332102130321061a52173a6537653635253712130321075a35273217353712130321075a321736372537192302130321075a32173537121303210217375a1a3712130)) = box27686_20_gram1356_run0 := by decide +kernel

def box27686_20_gram1356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1356_run0.bind (run row27686Orientation.signs 2 0x21733210))).map Grid.toRows)
def box27686_20_gram1356_run32 : Option (Grid 12) := box27686_20_gram1356_run32Rows.map Grid.ofRows
theorem box27686_20_gram1356_run32_eq : (box27686_20_gram1356_run0.bind (run row27686Orientation.signs 2 0x21733210)) = box27686_20_gram1356_run32 := by decide +kernel

theorem box27686_20_gram1356_run : box27686_20_gram1312_right.bind (run row27686Orientation.signs 34 0x217332102130321061a52173a6537653635253712130321075a35273217353712130321075a321736372537192302130321075a32173537121303210217375a1a3712130) = box27686_20_gram1356_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x217332102130321061a52173a6537653635253712130321075a35273217353712130321075a321736372537192302130321075a32173537121303210217375a1a3712130 box27686_20_gram1356_run0_eq (box27686_20_gram1356_run32_eq)

def box27686_20_gram1356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1356_run32 0 0 1 10 (138561058784771) false).map Grid.toRows)
def box27686_20_gram1356_left : Option (Grid 12) := box27686_20_gram1356_leftRows.map Grid.ofRows
theorem box27686_20_gram1356_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1356_run32 0 0 1 10 (138561058784771) false = box27686_20_gram1356_left := by decide +kernel

def box27686_20_gram1356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1356_run32 0 0 1 10 (138561058784771) true).map Grid.toRows)
def box27686_20_gram1356_right : Option (Grid 12) := box27686_20_gram1356_rightRows.map Grid.ofRows
theorem box27686_20_gram1356_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1356_run32 0 0 1 10 (138561058784771) true = box27686_20_gram1356_right := by decide +kernel

theorem box27686_20_gram1383_run : box27686_20_gram1311_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1311_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1311_right

def box27686_20_gram1383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1311_right 0 0 1 7 (-47313374026383) false).map Grid.toRows)
def box27686_20_gram1383_left : Option (Grid 12) := box27686_20_gram1383_leftRows.map Grid.ofRows
theorem box27686_20_gram1383_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1311_right 0 0 1 7 (-47313374026383) false = box27686_20_gram1383_left := by decide +kernel

def box27686_20_gram1383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1311_right 0 0 1 7 (-47313374026383) true).map Grid.toRows)
def box27686_20_gram1383_right : Option (Grid 12) := box27686_20_gram1383_rightRows.map Grid.ofRows
theorem box27686_20_gram1383_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1311_right 0 0 1 7 (-47313374026383) true = box27686_20_gram1383_right := by decide +kernel

def box27686_20_gram1384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1383_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_20_gram1384_run0 : Option (Grid 12) := box27686_20_gram1384_run0Rows.map Grid.ofRows
theorem box27686_20_gram1384_run0_eq : (box27686_20_gram1383_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_20_gram1384_run0 := by decide +kernel

theorem box27686_20_gram1384_run : box27686_20_gram1383_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_20_gram1384_run0 :=
  box27686_20_gram1384_run0_eq

def box27686_20_gram1384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1384_run0 0 0 1 10 (138561058784771) false).map Grid.toRows)
def box27686_20_gram1384_left : Option (Grid 12) := box27686_20_gram1384_leftRows.map Grid.ofRows
theorem box27686_20_gram1384_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1384_run0 0 0 1 10 (138561058784771) false = box27686_20_gram1384_left := by decide +kernel

def box27686_20_gram1384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1384_run0 0 0 1 10 (138561058784771) true).map Grid.toRows)
def box27686_20_gram1384_right : Option (Grid 12) := box27686_20_gram1384_rightRows.map Grid.ofRows
theorem box27686_20_gram1384_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1384_run0 0 0 1 10 (138561058784771) true = box27686_20_gram1384_right := by decide +kernel

def box27686_20_gram1406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1384_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_20_gram1406_run0 : Option (Grid 12) := box27686_20_gram1406_run0Rows.map Grid.ofRows
theorem box27686_20_gram1406_run0_eq : (box27686_20_gram1384_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_20_gram1406_run0 := by decide +kernel

theorem box27686_20_gram1406_run : box27686_20_gram1384_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_20_gram1406_run0 :=
  box27686_20_gram1406_run0_eq

def box27686_20_gram1406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1406_run0 0 0 3 7 (53227133008841) false).map Grid.toRows)
def box27686_20_gram1406_left : Option (Grid 12) := box27686_20_gram1406_leftRows.map Grid.ofRows
theorem box27686_20_gram1406_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1406_run0 0 0 3 7 (53227133008841) false = box27686_20_gram1406_left := by decide +kernel

def box27686_20_gram1406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1406_run0 0 0 3 7 (53227133008841) true).map Grid.toRows)
def box27686_20_gram1406_right : Option (Grid 12) := box27686_20_gram1406_rightRows.map Grid.ofRows
theorem box27686_20_gram1406_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1406_run0 0 0 3 7 (53227133008841) true = box27686_20_gram1406_right := by decide +kernel

def box27686_20_gram1431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1383_right.bind (run row27686Orientation.signs 6 0x217332109230213032102130))).map Grid.toRows)
def box27686_20_gram1431_run0 : Option (Grid 12) := box27686_20_gram1431_run0Rows.map Grid.ofRows
theorem box27686_20_gram1431_run0_eq : (box27686_20_gram1383_right.bind (run row27686Orientation.signs 6 0x217332109230213032102130)) = box27686_20_gram1431_run0 := by decide +kernel

theorem box27686_20_gram1431_run : box27686_20_gram1383_right.bind (run row27686Orientation.signs 6 0x217332109230213032102130) = box27686_20_gram1431_run0 :=
  box27686_20_gram1431_run0_eq

def box27686_20_gram1431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1431_run0 0 0 1 10 (138561058784771) false).map Grid.toRows)
def box27686_20_gram1431_left : Option (Grid 12) := box27686_20_gram1431_leftRows.map Grid.ofRows
theorem box27686_20_gram1431_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1431_run0 0 0 1 10 (138561058784771) false = box27686_20_gram1431_left := by decide +kernel

def box27686_20_gram1431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1431_run0 0 0 1 10 (138561058784771) true).map Grid.toRows)
def box27686_20_gram1431_right : Option (Grid 12) := box27686_20_gram1431_rightRows.map Grid.ofRows
theorem box27686_20_gram1431_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1431_run0 0 0 1 10 (138561058784771) true = box27686_20_gram1431_right := by decide +kernel

def box27686_20_gram1432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1431_left.bind (run row27686Orientation.signs 13 0x63723210217321303210217321303210217375a1a47121303210))).map Grid.toRows)
def box27686_20_gram1432_run0 : Option (Grid 12) := box27686_20_gram1432_run0Rows.map Grid.ofRows
theorem box27686_20_gram1432_run0_eq : (box27686_20_gram1431_left.bind (run row27686Orientation.signs 13 0x63723210217321303210217321303210217375a1a47121303210)) = box27686_20_gram1432_run0 := by decide +kernel

theorem box27686_20_gram1432_run : box27686_20_gram1431_left.bind (run row27686Orientation.signs 13 0x63723210217321303210217321303210217375a1a47121303210) = box27686_20_gram1432_run0 :=
  box27686_20_gram1432_run0_eq

def box27686_20_gram1432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1432_run0 0 0 3 7 (53227133008841) false).map Grid.toRows)
def box27686_20_gram1432_left : Option (Grid 12) := box27686_20_gram1432_leftRows.map Grid.ofRows
theorem box27686_20_gram1432_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1432_run0 0 0 3 7 (53227133008841) false = box27686_20_gram1432_left := by decide +kernel

def box27686_20_gram1432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1432_run0 0 0 3 7 (53227133008841) true).map Grid.toRows)
def box27686_20_gram1432_right : Option (Grid 12) := box27686_20_gram1432_rightRows.map Grid.ofRows
theorem box27686_20_gram1432_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1432_run0 0 0 3 7 (53227133008841) true = box27686_20_gram1432_right := by decide +kernel

theorem box27686_20_gram1489_run : box27686_20_gram1129_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1129_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1129_right

def box27686_20_gram1489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1129_right 0 0 1 7 (-70221029188515) false).map Grid.toRows)
def box27686_20_gram1489_left : Option (Grid 12) := box27686_20_gram1489_leftRows.map Grid.ofRows
theorem box27686_20_gram1489_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1129_right 0 0 1 7 (-70221029188515) false = box27686_20_gram1489_left := by decide +kernel

def box27686_20_gram1489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1129_right 0 0 1 7 (-70221029188515) true).map Grid.toRows)
def box27686_20_gram1489_right : Option (Grid 12) := box27686_20_gram1489_rightRows.map Grid.ofRows
theorem box27686_20_gram1489_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1129_right 0 0 1 7 (-70221029188515) true = box27686_20_gram1489_right := by decide +kernel

theorem box27686_20_gram1490_run : box27686_20_gram1489_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1489_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1489_left

def box27686_20_gram1490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1489_left 0 0 1 10 (161851649837042) false).map Grid.toRows)
def box27686_20_gram1490_left : Option (Grid 12) := box27686_20_gram1490_leftRows.map Grid.ofRows
theorem box27686_20_gram1490_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1489_left 0 0 1 10 (161851649837042) false = box27686_20_gram1490_left := by decide +kernel

def box27686_20_gram1490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1489_left 0 0 1 10 (161851649837042) true).map Grid.toRows)
def box27686_20_gram1490_right : Option (Grid 12) := box27686_20_gram1490_rightRows.map Grid.ofRows
theorem box27686_20_gram1490_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1489_left 0 0 1 10 (161851649837042) true = box27686_20_gram1490_right := by decide +kernel

theorem box27686_20_gram1491_run : box27686_20_gram1490_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1490_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1490_left

def box27686_20_gram1491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1490_left 0 0 3 7 (88867093120948) false).map Grid.toRows)
def box27686_20_gram1491_left : Option (Grid 12) := box27686_20_gram1491_leftRows.map Grid.ofRows
theorem box27686_20_gram1491_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1490_left 0 0 3 7 (88867093120948) false = box27686_20_gram1491_left := by decide +kernel

def box27686_20_gram1491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1490_left 0 0 3 7 (88867093120948) true).map Grid.toRows)
def box27686_20_gram1491_right : Option (Grid 12) := box27686_20_gram1491_rightRows.map Grid.ofRows
theorem box27686_20_gram1491_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1490_left 0 0 3 7 (88867093120948) true = box27686_20_gram1491_right := by decide +kernel

theorem box27686_20_gram1492_run : box27686_20_gram1491_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1491_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1491_left

def box27686_20_gram1492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1491_left 0 0 1 7 (-93128684350647) false).map Grid.toRows)
def box27686_20_gram1492_left : Option (Grid 12) := box27686_20_gram1492_leftRows.map Grid.ofRows
theorem box27686_20_gram1492_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1491_left 0 0 1 7 (-93128684350647) false = box27686_20_gram1492_left := by decide +kernel

def box27686_20_gram1492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1491_left 0 0 1 7 (-93128684350647) true).map Grid.toRows)
def box27686_20_gram1492_right : Option (Grid 12) := box27686_20_gram1492_rightRows.map Grid.ofRows
theorem box27686_20_gram1492_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1491_left 0 0 1 7 (-93128684350647) true = box27686_20_gram1492_right := by decide +kernel

def box27686_20_gram1498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1492_right.bind (run row27686Orientation.signs 5 0x95415431437197317031))).map Grid.toRows)
def box27686_20_gram1498_run0 : Option (Grid 12) := box27686_20_gram1498_run0Rows.map Grid.ofRows
theorem box27686_20_gram1498_run0_eq : (box27686_20_gram1492_right.bind (run row27686Orientation.signs 5 0x95415431437197317031)) = box27686_20_gram1498_run0 := by decide +kernel

theorem box27686_20_gram1498_run : box27686_20_gram1492_right.bind (run row27686Orientation.signs 5 0x95415431437197317031) = box27686_20_gram1498_run0 :=
  box27686_20_gram1498_run0_eq

def box27686_20_gram1498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1498_run0 0 0 1 10 (138943994674910) false).map Grid.toRows)
def box27686_20_gram1498_left : Option (Grid 12) := box27686_20_gram1498_leftRows.map Grid.ofRows
theorem box27686_20_gram1498_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1498_run0 0 0 1 10 (138943994674910) false = box27686_20_gram1498_left := by decide +kernel

def box27686_20_gram1498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1498_run0 0 0 1 10 (138943994674910) true).map Grid.toRows)
def box27686_20_gram1498_right : Option (Grid 12) := box27686_20_gram1498_rightRows.map Grid.ofRows
theorem box27686_20_gram1498_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1498_run0 0 0 1 10 (138943994674910) true = box27686_20_gram1498_right := by decide +kernel

theorem box27686_20_gram1553_run : box27686_20_gram1489_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1489_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1489_right

def box27686_20_gram1553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1489_right 0 0 1 10 (161851649837042) false).map Grid.toRows)
def box27686_20_gram1553_left : Option (Grid 12) := box27686_20_gram1553_leftRows.map Grid.ofRows
theorem box27686_20_gram1553_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1489_right 0 0 1 10 (161851649837042) false = box27686_20_gram1553_left := by decide +kernel

def box27686_20_gram1553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1489_right 0 0 1 10 (161851649837042) true).map Grid.toRows)
def box27686_20_gram1553_right : Option (Grid 12) := box27686_20_gram1553_rightRows.map Grid.ofRows
theorem box27686_20_gram1553_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1489_right 0 0 1 10 (161851649837042) true = box27686_20_gram1553_right := by decide +kernel

theorem box27686_20_gram1554_run : box27686_20_gram1553_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1553_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1553_left

def box27686_20_gram1554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1553_left 0 0 3 7 (88867093120948) false).map Grid.toRows)
def box27686_20_gram1554_left : Option (Grid 12) := box27686_20_gram1554_leftRows.map Grid.ofRows
theorem box27686_20_gram1554_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1553_left 0 0 3 7 (88867093120948) false = box27686_20_gram1554_left := by decide +kernel

def box27686_20_gram1554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1553_left 0 0 3 7 (88867093120948) true).map Grid.toRows)
def box27686_20_gram1554_right : Option (Grid 12) := box27686_20_gram1554_rightRows.map Grid.ofRows
theorem box27686_20_gram1554_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1553_left 0 0 3 7 (88867093120948) true = box27686_20_gram1554_right := by decide +kernel

theorem box27686_20_gram1555_run : box27686_20_gram1554_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1554_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1554_left

def box27686_20_gram1555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1554_left 0 0 1 7 (-47313374026383) false).map Grid.toRows)
def box27686_20_gram1555_left : Option (Grid 12) := box27686_20_gram1555_leftRows.map Grid.ofRows
theorem box27686_20_gram1555_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1554_left 0 0 1 7 (-47313374026383) false = box27686_20_gram1555_left := by decide +kernel

def box27686_20_gram1555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1554_left 0 0 1 7 (-47313374026383) true).map Grid.toRows)
def box27686_20_gram1555_right : Option (Grid 12) := box27686_20_gram1555_rightRows.map Grid.ofRows
theorem box27686_20_gram1555_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1554_left 0 0 1 7 (-47313374026383) true = box27686_20_gram1555_right := by decide +kernel

theorem box27686_20_gram1556_run : box27686_20_gram1555_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1555_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1555_left

def box27686_20_gram1556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1555_left 0 0 1 10 (138943994674910) false).map Grid.toRows)
def box27686_20_gram1556_left : Option (Grid 12) := box27686_20_gram1556_leftRows.map Grid.ofRows
theorem box27686_20_gram1556_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1555_left 0 0 1 10 (138943994674910) false = box27686_20_gram1556_left := by decide +kernel

def box27686_20_gram1556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1555_left 0 0 1 10 (138943994674910) true).map Grid.toRows)
def box27686_20_gram1556_right : Option (Grid 12) := box27686_20_gram1556_rightRows.map Grid.ofRows
theorem box27686_20_gram1556_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1555_left 0 0 1 10 (138943994674910) true = box27686_20_gram1556_right := by decide +kernel

def box27686_20_gram1557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1556_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_20_gram1557_run0 : Option (Grid 12) := box27686_20_gram1557_run0Rows.map Grid.ofRows
theorem box27686_20_gram1557_run0_eq : (box27686_20_gram1556_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_20_gram1557_run0 := by decide +kernel

theorem box27686_20_gram1557_run : box27686_20_gram1556_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_20_gram1557_run0 :=
  box27686_20_gram1557_run0_eq

def box27686_20_gram1557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1557_run0 0 0 3 7 (76987106416912) false).map Grid.toRows)
def box27686_20_gram1557_left : Option (Grid 12) := box27686_20_gram1557_leftRows.map Grid.ofRows
theorem box27686_20_gram1557_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1557_run0 0 0 3 7 (76987106416912) false = box27686_20_gram1557_left := by decide +kernel

def box27686_20_gram1557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1557_run0 0 0 3 7 (76987106416912) true).map Grid.toRows)
def box27686_20_gram1557_right : Option (Grid 12) := box27686_20_gram1557_rightRows.map Grid.ofRows
theorem box27686_20_gram1557_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1557_run0 0 0 3 7 (76987106416912) true = box27686_20_gram1557_right := by decide +kernel

def box27686_20_gram1609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1555_right.bind (run row27686Orientation.signs 3 0x3270a0727031))).map Grid.toRows)
def box27686_20_gram1609_run0 : Option (Grid 12) := box27686_20_gram1609_run0Rows.map Grid.ofRows
theorem box27686_20_gram1609_run0_eq : (box27686_20_gram1555_right.bind (run row27686Orientation.signs 3 0x3270a0727031)) = box27686_20_gram1609_run0 := by decide +kernel

theorem box27686_20_gram1609_run : box27686_20_gram1555_right.bind (run row27686Orientation.signs 3 0x3270a0727031) = box27686_20_gram1609_run0 :=
  box27686_20_gram1609_run0_eq

def box27686_20_gram1609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1609_run0 0 0 1 10 (138943994674910) false).map Grid.toRows)
def box27686_20_gram1609_left : Option (Grid 12) := box27686_20_gram1609_leftRows.map Grid.ofRows
theorem box27686_20_gram1609_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1609_run0 0 0 1 10 (138943994674910) false = box27686_20_gram1609_left := by decide +kernel

def box27686_20_gram1609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1609_run0 0 0 1 10 (138943994674910) true).map Grid.toRows)
def box27686_20_gram1609_right : Option (Grid 12) := box27686_20_gram1609_rightRows.map Grid.ofRows
theorem box27686_20_gram1609_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1609_run0 0 0 1 10 (138943994674910) true = box27686_20_gram1609_right := by decide +kernel

def box27686_20_gram1610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1609_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_20_gram1610_run0 : Option (Grid 12) := box27686_20_gram1610_run0Rows.map Grid.ofRows
theorem box27686_20_gram1610_run0_eq : (box27686_20_gram1609_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_20_gram1610_run0 := by decide +kernel

theorem box27686_20_gram1610_run : box27686_20_gram1609_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_20_gram1610_run0 :=
  box27686_20_gram1610_run0_eq

def box27686_20_gram1610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1610_run0 0 0 3 7 (76987106416912) false).map Grid.toRows)
def box27686_20_gram1610_left : Option (Grid 12) := box27686_20_gram1610_leftRows.map Grid.ofRows
theorem box27686_20_gram1610_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1610_run0 0 0 3 7 (76987106416912) false = box27686_20_gram1610_left := by decide +kernel

def box27686_20_gram1610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1610_run0 0 0 3 7 (76987106416912) true).map Grid.toRows)
def box27686_20_gram1610_right : Option (Grid 12) := box27686_20_gram1610_rightRows.map Grid.ofRows
theorem box27686_20_gram1610_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1610_run0 0 0 3 7 (76987106416912) true = box27686_20_gram1610_right := by decide +kernel

theorem box27686_20_gram1640_run : box27686_20_gram1554_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1554_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1554_right

def box27686_20_gram1640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1554_right 0 0 1 7 (-47313374026383) false).map Grid.toRows)
def box27686_20_gram1640_left : Option (Grid 12) := box27686_20_gram1640_leftRows.map Grid.ofRows
theorem box27686_20_gram1640_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1554_right 0 0 1 7 (-47313374026383) false = box27686_20_gram1640_left := by decide +kernel

def box27686_20_gram1640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1554_right 0 0 1 7 (-47313374026383) true).map Grid.toRows)
def box27686_20_gram1640_right : Option (Grid 12) := box27686_20_gram1640_rightRows.map Grid.ofRows
theorem box27686_20_gram1640_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1554_right 0 0 1 7 (-47313374026383) true = box27686_20_gram1640_right := by decide +kernel

def box27686_20_gram1641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1640_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_20_gram1641_run0 : Option (Grid 12) := box27686_20_gram1641_run0Rows.map Grid.ofRows
theorem box27686_20_gram1641_run0_eq : (box27686_20_gram1640_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_20_gram1641_run0 := by decide +kernel

theorem box27686_20_gram1641_run : box27686_20_gram1640_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_20_gram1641_run0 :=
  box27686_20_gram1641_run0_eq

def box27686_20_gram1641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1641_run0 0 0 1 10 (138943994674910) false).map Grid.toRows)
def box27686_20_gram1641_left : Option (Grid 12) := box27686_20_gram1641_leftRows.map Grid.ofRows
theorem box27686_20_gram1641_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1641_run0 0 0 1 10 (138943994674910) false = box27686_20_gram1641_left := by decide +kernel

def box27686_20_gram1641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1641_run0 0 0 1 10 (138943994674910) true).map Grid.toRows)
def box27686_20_gram1641_right : Option (Grid 12) := box27686_20_gram1641_rightRows.map Grid.ofRows
theorem box27686_20_gram1641_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1641_run0 0 0 1 10 (138943994674910) true = box27686_20_gram1641_right := by decide +kernel

def box27686_20_gram1642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1641_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
def box27686_20_gram1642_run0 : Option (Grid 12) := box27686_20_gram1642_run0Rows.map Grid.ofRows
theorem box27686_20_gram1642_run0_eq : (box27686_20_gram1641_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_20_gram1642_run0 := by decide +kernel

theorem box27686_20_gram1642_run : box27686_20_gram1641_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_20_gram1642_run0 :=
  box27686_20_gram1642_run0_eq

def box27686_20_gram1642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1642_run0 0 0 3 7 (100747079824984) false).map Grid.toRows)
def box27686_20_gram1642_left : Option (Grid 12) := box27686_20_gram1642_leftRows.map Grid.ofRows
theorem box27686_20_gram1642_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1642_run0 0 0 3 7 (100747079824984) false = box27686_20_gram1642_left := by decide +kernel

def box27686_20_gram1642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1642_run0 0 0 3 7 (100747079824984) true).map Grid.toRows)
def box27686_20_gram1642_right : Option (Grid 12) := box27686_20_gram1642_rightRows.map Grid.ofRows
theorem box27686_20_gram1642_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1642_run0 0 0 3 7 (100747079824984) true = box27686_20_gram1642_right := by decide +kernel

def box27686_20_gram1710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram612_right.bind (run row27686Orientation.signs 2 0x32102130))).map Grid.toRows)
def box27686_20_gram1710_run0 : Option (Grid 12) := box27686_20_gram1710_run0Rows.map Grid.ofRows
theorem box27686_20_gram1710_run0_eq : (box27686_20_gram612_right.bind (run row27686Orientation.signs 2 0x32102130)) = box27686_20_gram1710_run0 := by decide +kernel

theorem box27686_20_gram1710_run : box27686_20_gram612_right.bind (run row27686Orientation.signs 2 0x32102130) = box27686_20_gram1710_run0 :=
  box27686_20_gram1710_run0_eq

def box27686_20_gram1710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1710_run0 0 0 1 10 (116036339512778) false).map Grid.toRows)
def box27686_20_gram1710_left : Option (Grid 12) := box27686_20_gram1710_leftRows.map Grid.ofRows
theorem box27686_20_gram1710_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1710_run0 0 0 1 10 (116036339512778) false = box27686_20_gram1710_left := by decide +kernel

def box27686_20_gram1710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1710_run0 0 0 1 10 (116036339512778) true).map Grid.toRows)
def box27686_20_gram1710_right : Option (Grid 12) := box27686_20_gram1710_rightRows.map Grid.ofRows
theorem box27686_20_gram1710_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1710_run0 0 0 1 10 (116036339512778) true = box27686_20_gram1710_right := by decide +kernel

theorem box27686_20_gram1711_run : box27686_20_gram1710_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1710_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1710_left

def box27686_20_gram1711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1710_left 0 0 1 7 (-83330993421929) false).map Grid.toRows)
def box27686_20_gram1711_left : Option (Grid 12) := box27686_20_gram1711_leftRows.map Grid.ofRows
theorem box27686_20_gram1711_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1710_left 0 0 1 7 (-83330993421929) false = box27686_20_gram1711_left := by decide +kernel

def box27686_20_gram1711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1710_left 0 0 1 7 (-83330993421929) true).map Grid.toRows)
def box27686_20_gram1711_right : Option (Grid 12) := box27686_20_gram1711_rightRows.map Grid.ofRows
theorem box27686_20_gram1711_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1710_left 0 0 1 7 (-83330993421929) true = box27686_20_gram1711_right := by decide +kernel

theorem box27686_20_gram1713_run : box27686_20_gram1711_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1711_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1711_right

def box27686_20_gram1713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1711_right 0 0 3 7 (160147013345163) false).map Grid.toRows)
def box27686_20_gram1713_left : Option (Grid 12) := box27686_20_gram1713_leftRows.map Grid.ofRows
theorem box27686_20_gram1713_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1711_right 0 0 3 7 (160147013345163) false = box27686_20_gram1713_left := by decide +kernel

def box27686_20_gram1713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1711_right 0 0 3 7 (160147013345163) true).map Grid.toRows)
def box27686_20_gram1713_right : Option (Grid 12) := box27686_20_gram1713_rightRows.map Grid.ofRows
theorem box27686_20_gram1713_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1711_right 0 0 3 7 (160147013345163) true = box27686_20_gram1713_right := by decide +kernel

theorem box27686_20_gram1714_run : box27686_20_gram1713_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1713_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1713_left

def box27686_20_gram1714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1713_left 0 0 1 10 (70221029188514) false).map Grid.toRows)
def box27686_20_gram1714_left : Option (Grid 12) := box27686_20_gram1714_leftRows.map Grid.ofRows
theorem box27686_20_gram1714_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1713_left 0 0 1 10 (70221029188514) false = box27686_20_gram1714_left := by decide +kernel

def box27686_20_gram1714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1713_left 0 0 1 10 (70221029188514) true).map Grid.toRows)
def box27686_20_gram1714_right : Option (Grid 12) := box27686_20_gram1714_rightRows.map Grid.ofRows
theorem box27686_20_gram1714_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1713_left 0 0 1 10 (70221029188514) true = box27686_20_gram1714_right := by decide +kernel

theorem box27686_20_gram1726_run : box27686_20_gram1714_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1714_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1714_right

def box27686_20_gram1726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1714_right 0 0 1 7 (-53868356143090) false).map Grid.toRows)
def box27686_20_gram1726_left : Option (Grid 12) := box27686_20_gram1726_leftRows.map Grid.ofRows
theorem box27686_20_gram1726_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1714_right 0 0 1 7 (-53868356143090) false = box27686_20_gram1726_left := by decide +kernel

def box27686_20_gram1726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1714_right 0 0 1 7 (-53868356143090) true).map Grid.toRows)
def box27686_20_gram1726_right : Option (Grid 12) := box27686_20_gram1726_rightRows.map Grid.ofRows
theorem box27686_20_gram1726_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1714_right 0 0 1 7 (-53868356143090) true = box27686_20_gram1726_right := by decide +kernel

theorem box27686_20_gram1732_run : box27686_20_gram1726_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1726_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1726_right

def box27686_20_gram1732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1726_right 0 0 3 7 (136387039937091) false).map Grid.toRows)
def box27686_20_gram1732_left : Option (Grid 12) := box27686_20_gram1732_leftRows.map Grid.ofRows
theorem box27686_20_gram1732_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1726_right 0 0 3 7 (136387039937091) false = box27686_20_gram1732_left := by decide +kernel

def box27686_20_gram1732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1726_right 0 0 3 7 (136387039937091) true).map Grid.toRows)
def box27686_20_gram1732_right : Option (Grid 12) := box27686_20_gram1732_rightRows.map Grid.ofRows
theorem box27686_20_gram1732_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1726_right 0 0 3 7 (136387039937091) true = box27686_20_gram1732_right := by decide +kernel

def box27686_20_gram1733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1732_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_20_gram1733_run0 : Option (Grid 12) := box27686_20_gram1733_run0Rows.map Grid.ofRows
theorem box27686_20_gram1733_run0_eq : (box27686_20_gram1732_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_20_gram1733_run0 := by decide +kernel

theorem box27686_20_gram1733_run : box27686_20_gram1732_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_20_gram1733_run0 :=
  box27686_20_gram1733_run0_eq

def box27686_20_gram1733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1733_run0 0 0 1 10 (93128684350646) false).map Grid.toRows)
def box27686_20_gram1733_left : Option (Grid 12) := box27686_20_gram1733_leftRows.map Grid.ofRows
theorem box27686_20_gram1733_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1733_run0 0 0 1 10 (93128684350646) false = box27686_20_gram1733_left := by decide +kernel

def box27686_20_gram1733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1733_run0 0 0 1 10 (93128684350646) true).map Grid.toRows)
def box27686_20_gram1733_right : Option (Grid 12) := box27686_20_gram1733_rightRows.map Grid.ofRows
theorem box27686_20_gram1733_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1733_run0 0 0 1 10 (93128684350646) true = box27686_20_gram1733_right := by decide +kernel

def box27686_20_gram1734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1733_left.bind (run row27686Orientation.signs 2 0x807387a1))).map Grid.toRows)
def box27686_20_gram1734_run0 : Option (Grid 12) := box27686_20_gram1734_run0Rows.map Grid.ofRows
theorem box27686_20_gram1734_run0_eq : (box27686_20_gram1733_left.bind (run row27686Orientation.signs 2 0x807387a1)) = box27686_20_gram1734_run0 := by decide +kernel

theorem box27686_20_gram1734_run : box27686_20_gram1733_left.bind (run row27686Orientation.signs 2 0x807387a1) = box27686_20_gram1734_run0 :=
  box27686_20_gram1734_run0_eq

def box27686_20_gram1734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1734_run0 0 0 1 7 (-39137037503670) false).map Grid.toRows)
def box27686_20_gram1734_left : Option (Grid 12) := box27686_20_gram1734_leftRows.map Grid.ofRows
theorem box27686_20_gram1734_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1734_run0 0 0 1 7 (-39137037503670) false = box27686_20_gram1734_left := by decide +kernel

def box27686_20_gram1734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1734_run0 0 0 1 7 (-39137037503670) true).map Grid.toRows)
def box27686_20_gram1734_right : Option (Grid 12) := box27686_20_gram1734_rightRows.map Grid.ofRows
theorem box27686_20_gram1734_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1734_run0 0 0 1 7 (-39137037503670) true = box27686_20_gram1734_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
