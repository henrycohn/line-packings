module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_19_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (207297524254374, 207482242207841)))).map Grid.toRows)
def box27686_19_start : Option (Grid 12) := box27686_19_startRows.map Grid.ofRows
theorem box27686_19_start_eq : (some (angleStart row27686Pattern row27686Cuts (207297524254374, 207482242207841))) = box27686_19_start := by decide +kernel

def box27686_19_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_start.bind (run row27686Orientation.signs 4 0x3210213043909140))).map Grid.toRows)
def box27686_19_gram0_run0 : Option (Grid 12) := box27686_19_gram0_run0Rows.map Grid.ofRows
theorem box27686_19_gram0_run0_eq : (box27686_19_start.bind (run row27686Orientation.signs 4 0x3210213043909140)) = box27686_19_gram0_run0 := by decide +kernel

theorem box27686_19_gram0_run : box27686_19_start.bind (run row27686Orientation.signs 4 0x3210213043909140) = box27686_19_gram0_run0 :=
  box27686_19_gram0_run0_eq

def box27686_19_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram0_run0 0 0 3 7 (17170944144063) false).map Grid.toRows)
def box27686_19_gram0_left : Option (Grid 12) := box27686_19_gram0_leftRows.map Grid.ofRows
theorem box27686_19_gram0_left_eq : splitChild? row27686Orientation.signs box27686_19_gram0_run0 0 0 3 7 (17170944144063) false = box27686_19_gram0_left := by decide +kernel

def box27686_19_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram0_run0 0 0 3 7 (17170944144063) true).map Grid.toRows)
def box27686_19_gram0_right : Option (Grid 12) := box27686_19_gram0_rightRows.map Grid.ofRows
theorem box27686_19_gram0_right_eq : splitChild? row27686Orientation.signs box27686_19_gram0_run0 0 0 3 7 (17170944144063) true = box27686_19_gram0_right := by decide +kernel

theorem box27686_19_gram1_run : box27686_19_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram0_left

def box27686_19_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram0_left 0 0 3 7 (-77984704887826) false).map Grid.toRows)
def box27686_19_gram1_left : Option (Grid 12) := box27686_19_gram1_leftRows.map Grid.ofRows
theorem box27686_19_gram1_left_eq : splitChild? row27686Orientation.signs box27686_19_gram0_left 0 0 3 7 (-77984704887826) false = box27686_19_gram1_left := by decide +kernel

def box27686_19_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram0_left 0 0 3 7 (-77984704887826) true).map Grid.toRows)
def box27686_19_gram1_right : Option (Grid 12) := box27686_19_gram1_rightRows.map Grid.ofRows
theorem box27686_19_gram1_right_eq : splitChild? row27686Orientation.signs box27686_19_gram0_left 0 0 3 7 (-77984704887826) true = box27686_19_gram1_right := by decide +kernel

theorem box27686_19_gram25_run : box27686_19_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1_right

def box27686_19_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1_right 0 0 1 7 (-115671781314305) false).map Grid.toRows)
def box27686_19_gram25_left : Option (Grid 12) := box27686_19_gram25_leftRows.map Grid.ofRows
theorem box27686_19_gram25_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1_right 0 0 1 7 (-115671781314305) false = box27686_19_gram25_left := by decide +kernel

def box27686_19_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1_right 0 0 1 7 (-115671781314305) true).map Grid.toRows)
def box27686_19_gram25_right : Option (Grid 12) := box27686_19_gram25_rightRows.map Grid.ofRows
theorem box27686_19_gram25_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1_right 0 0 1 7 (-115671781314305) true = box27686_19_gram25_right := by decide +kernel

def box27686_19_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram25_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
def box27686_19_gram26_run0 : Option (Grid 12) := box27686_19_gram26_run0Rows.map Grid.ofRows
theorem box27686_19_gram26_run0_eq : (box27686_19_gram25_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_19_gram26_run0 := by decide +kernel

theorem box27686_19_gram26_run : box27686_19_gram25_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_19_gram26_run0 :=
  box27686_19_gram26_run0_eq

def box27686_19_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram26_run0 0 0 1 10 (115671781314304) false).map Grid.toRows)
def box27686_19_gram26_left : Option (Grid 12) := box27686_19_gram26_leftRows.map Grid.ofRows
theorem box27686_19_gram26_left_eq : splitChild? row27686Orientation.signs box27686_19_gram26_run0 0 0 1 10 (115671781314304) false = box27686_19_gram26_left := by decide +kernel

def box27686_19_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram26_run0 0 0 1 10 (115671781314304) true).map Grid.toRows)
def box27686_19_gram26_right : Option (Grid 12) := box27686_19_gram26_rightRows.map Grid.ofRows
theorem box27686_19_gram26_right_eq : splitChild? row27686Orientation.signs box27686_19_gram26_run0 0 0 1 10 (115671781314304) true = box27686_19_gram26_right := by decide +kernel

theorem box27686_19_gram27_run : box27686_19_gram26_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram26_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram26_left

def box27686_19_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram26_left 0 0 3 7 (-30406880371882) false).map Grid.toRows)
def box27686_19_gram27_left : Option (Grid 12) := box27686_19_gram27_leftRows.map Grid.ofRows
theorem box27686_19_gram27_left_eq : splitChild? row27686Orientation.signs box27686_19_gram26_left 0 0 3 7 (-30406880371882) false = box27686_19_gram27_left := by decide +kernel

def box27686_19_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram26_left 0 0 3 7 (-30406880371882) true).map Grid.toRows)
def box27686_19_gram27_right : Option (Grid 12) := box27686_19_gram27_rightRows.map Grid.ofRows
theorem box27686_19_gram27_right_eq : splitChild? row27686Orientation.signs box27686_19_gram26_left 0 0 3 7 (-30406880371882) true = box27686_19_gram27_right := by decide +kernel

theorem box27686_19_gram104_run : box27686_19_gram26_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram26_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram26_right

def box27686_19_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram26_right 0 0 3 7 (-30406880371882) false).map Grid.toRows)
def box27686_19_gram104_left : Option (Grid 12) := box27686_19_gram104_leftRows.map Grid.ofRows
theorem box27686_19_gram104_left_eq : splitChild? row27686Orientation.signs box27686_19_gram26_right 0 0 3 7 (-30406880371882) false = box27686_19_gram104_left := by decide +kernel

def box27686_19_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram26_right 0 0 3 7 (-30406880371882) true).map Grid.toRows)
def box27686_19_gram104_right : Option (Grid 12) := box27686_19_gram104_rightRows.map Grid.ofRows
theorem box27686_19_gram104_right_eq : splitChild? row27686Orientation.signs box27686_19_gram26_right 0 0 3 7 (-30406880371882) true = box27686_19_gram104_right := by decide +kernel

theorem box27686_19_gram138_run : box27686_19_gram104_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram104_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram104_right

def box27686_19_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram104_right 0 0 1 10 (161577011761072) false).map Grid.toRows)
def box27686_19_gram138_left : Option (Grid 12) := box27686_19_gram138_leftRows.map Grid.ofRows
theorem box27686_19_gram138_left_eq : splitChild? row27686Orientation.signs box27686_19_gram104_right 0 0 1 10 (161577011761072) false = box27686_19_gram138_left := by decide +kernel

def box27686_19_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram104_right 0 0 1 10 (161577011761072) true).map Grid.toRows)
def box27686_19_gram138_right : Option (Grid 12) := box27686_19_gram138_rightRows.map Grid.ofRows
theorem box27686_19_gram138_right_eq : splitChild? row27686Orientation.signs box27686_19_gram104_right 0 0 1 10 (161577011761072) true = box27686_19_gram138_right := by decide +kernel

theorem box27686_19_gram139_run : box27686_19_gram138_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram138_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram138_left

def box27686_19_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram138_left 0 0 1 7 (-161577011761073) false).map Grid.toRows)
def box27686_19_gram139_left : Option (Grid 12) := box27686_19_gram139_leftRows.map Grid.ofRows
theorem box27686_19_gram139_left_eq : splitChild? row27686Orientation.signs box27686_19_gram138_left 0 0 1 7 (-161577011761073) false = box27686_19_gram139_left := by decide +kernel

def box27686_19_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram138_left 0 0 1 7 (-161577011761073) true).map Grid.toRows)
def box27686_19_gram139_right : Option (Grid 12) := box27686_19_gram139_rightRows.map Grid.ofRows
theorem box27686_19_gram139_right_eq : splitChild? row27686Orientation.signs box27686_19_gram138_left 0 0 1 7 (-161577011761073) true = box27686_19_gram139_right := by decide +kernel

def box27686_19_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram139_right.bind (run row27686Orientation.signs 4 0x435175a154a1a471))).map Grid.toRows)
def box27686_19_gram147_run0 : Option (Grid 12) := box27686_19_gram147_run0Rows.map Grid.ofRows
theorem box27686_19_gram147_run0_eq : (box27686_19_gram139_right.bind (run row27686Orientation.signs 4 0x435175a154a1a471)) = box27686_19_gram147_run0 := by decide +kernel

theorem box27686_19_gram147_run : box27686_19_gram139_right.bind (run row27686Orientation.signs 4 0x435175a154a1a471) = box27686_19_gram147_run0 :=
  box27686_19_gram147_run0_eq

def box27686_19_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram147_run0 0 0 3 7 (-6617968113910) false).map Grid.toRows)
def box27686_19_gram147_left : Option (Grid 12) := box27686_19_gram147_leftRows.map Grid.ofRows
theorem box27686_19_gram147_left_eq : splitChild? row27686Orientation.signs box27686_19_gram147_run0 0 0 3 7 (-6617968113910) false = box27686_19_gram147_left := by decide +kernel

def box27686_19_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram147_run0 0 0 3 7 (-6617968113910) true).map Grid.toRows)
def box27686_19_gram147_right : Option (Grid 12) := box27686_19_gram147_rightRows.map Grid.ofRows
theorem box27686_19_gram147_right_eq : splitChild? row27686Orientation.signs box27686_19_gram147_run0 0 0 3 7 (-6617968113910) true = box27686_19_gram147_right := by decide +kernel

theorem box27686_19_gram235_run : box27686_19_gram25_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram25_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram25_right

def box27686_19_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram25_right 0 0 1 10 (115671781314304) false).map Grid.toRows)
def box27686_19_gram235_left : Option (Grid 12) := box27686_19_gram235_leftRows.map Grid.ofRows
theorem box27686_19_gram235_left_eq : splitChild? row27686Orientation.signs box27686_19_gram25_right 0 0 1 10 (115671781314304) false = box27686_19_gram235_left := by decide +kernel

def box27686_19_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram25_right 0 0 1 10 (115671781314304) true).map Grid.toRows)
def box27686_19_gram235_right : Option (Grid 12) := box27686_19_gram235_rightRows.map Grid.ofRows
theorem box27686_19_gram235_right_eq : splitChild? row27686Orientation.signs box27686_19_gram25_right 0 0 1 10 (115671781314304) true = box27686_19_gram235_right := by decide +kernel

theorem box27686_19_gram236_run : box27686_19_gram235_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram235_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram235_left

def box27686_19_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram235_left 0 0 3 7 (-30406880371882) false).map Grid.toRows)
def box27686_19_gram236_left : Option (Grid 12) := box27686_19_gram236_leftRows.map Grid.ofRows
theorem box27686_19_gram236_left_eq : splitChild? row27686Orientation.signs box27686_19_gram235_left 0 0 3 7 (-30406880371882) false = box27686_19_gram236_left := by decide +kernel

def box27686_19_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram235_left 0 0 3 7 (-30406880371882) true).map Grid.toRows)
def box27686_19_gram236_right : Option (Grid 12) := box27686_19_gram236_rightRows.map Grid.ofRows
theorem box27686_19_gram236_right_eq : splitChild? row27686Orientation.signs box27686_19_gram235_left 0 0 3 7 (-30406880371882) true = box27686_19_gram236_right := by decide +kernel

def box27686_19_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram236_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_19_gram262_run0 : Option (Grid 12) := box27686_19_gram262_run0Rows.map Grid.ofRows
theorem box27686_19_gram262_run0_eq : (box27686_19_gram236_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_19_gram262_run0 := by decide +kernel

theorem box27686_19_gram262_run : box27686_19_gram236_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_19_gram262_run0 :=
  box27686_19_gram262_run0_eq

def box27686_19_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram262_run0 0 0 1 7 (-69766550867537) false).map Grid.toRows)
def box27686_19_gram262_left : Option (Grid 12) := box27686_19_gram262_leftRows.map Grid.ofRows
theorem box27686_19_gram262_left_eq : splitChild? row27686Orientation.signs box27686_19_gram262_run0 0 0 1 7 (-69766550867537) false = box27686_19_gram262_left := by decide +kernel

def box27686_19_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram262_run0 0 0 1 7 (-69766550867537) true).map Grid.toRows)
def box27686_19_gram262_right : Option (Grid 12) := box27686_19_gram262_rightRows.map Grid.ofRows
theorem box27686_19_gram262_right_eq : splitChild? row27686Orientation.signs box27686_19_gram262_run0 0 0 1 7 (-69766550867537) true = box27686_19_gram262_right := by decide +kernel

theorem box27686_19_gram263_run : box27686_19_gram262_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram262_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram262_left

def box27686_19_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram262_left 0 0 1 10 (69766550867536) false).map Grid.toRows)
def box27686_19_gram263_left : Option (Grid 12) := box27686_19_gram263_leftRows.map Grid.ofRows
theorem box27686_19_gram263_left_eq : splitChild? row27686Orientation.signs box27686_19_gram262_left 0 0 1 10 (69766550867536) false = box27686_19_gram263_left := by decide +kernel

def box27686_19_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram262_left 0 0 1 10 (69766550867536) true).map Grid.toRows)
def box27686_19_gram263_right : Option (Grid 12) := box27686_19_gram263_rightRows.map Grid.ofRows
theorem box27686_19_gram263_right_eq : splitChild? row27686Orientation.signs box27686_19_gram262_left 0 0 1 10 (69766550867536) true = box27686_19_gram263_right := by decide +kernel

theorem box27686_19_gram279_run : box27686_19_gram263_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram263_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram263_right

def box27686_19_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram263_right 0 0 3 7 (-6617968113910) false).map Grid.toRows)
def box27686_19_gram279_left : Option (Grid 12) := box27686_19_gram279_leftRows.map Grid.ofRows
theorem box27686_19_gram279_left_eq : splitChild? row27686Orientation.signs box27686_19_gram263_right 0 0 3 7 (-6617968113910) false = box27686_19_gram279_left := by decide +kernel

def box27686_19_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram263_right 0 0 3 7 (-6617968113910) true).map Grid.toRows)
def box27686_19_gram279_right : Option (Grid 12) := box27686_19_gram279_rightRows.map Grid.ofRows
theorem box27686_19_gram279_right_eq : splitChild? row27686Orientation.signs box27686_19_gram263_right 0 0 3 7 (-6617968113910) true = box27686_19_gram279_right := by decide +kernel

def box27686_19_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram262_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_19_gram310_run0 : Option (Grid 12) := box27686_19_gram310_run0Rows.map Grid.ofRows
theorem box27686_19_gram310_run0_eq : (box27686_19_gram262_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_19_gram310_run0 := by decide +kernel

theorem box27686_19_gram310_run : box27686_19_gram262_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_19_gram310_run0 :=
  box27686_19_gram310_run0_eq

def box27686_19_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram310_run0 0 0 1 10 (69766550867536) false).map Grid.toRows)
def box27686_19_gram310_left : Option (Grid 12) := box27686_19_gram310_leftRows.map Grid.ofRows
theorem box27686_19_gram310_left_eq : splitChild? row27686Orientation.signs box27686_19_gram310_run0 0 0 1 10 (69766550867536) false = box27686_19_gram310_left := by decide +kernel

def box27686_19_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram310_run0 0 0 1 10 (69766550867536) true).map Grid.toRows)
def box27686_19_gram310_right : Option (Grid 12) := box27686_19_gram310_rightRows.map Grid.ofRows
theorem box27686_19_gram310_right_eq : splitChild? row27686Orientation.signs box27686_19_gram310_run0 0 0 1 10 (69766550867536) true = box27686_19_gram310_right := by decide +kernel

def box27686_19_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram310_right.bind (run row27686Orientation.signs 9 0x217332102173213032102173321021732130))).map Grid.toRows)
def box27686_19_gram322_run0 : Option (Grid 12) := box27686_19_gram322_run0Rows.map Grid.ofRows
theorem box27686_19_gram322_run0_eq : (box27686_19_gram310_right.bind (run row27686Orientation.signs 9 0x217332102173213032102173321021732130)) = box27686_19_gram322_run0 := by decide +kernel

theorem box27686_19_gram322_run : box27686_19_gram310_right.bind (run row27686Orientation.signs 9 0x217332102173213032102173321021732130) = box27686_19_gram322_run0 :=
  box27686_19_gram322_run0_eq

def box27686_19_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram322_run0 0 0 3 7 (-6617968113910) false).map Grid.toRows)
def box27686_19_gram322_left : Option (Grid 12) := box27686_19_gram322_leftRows.map Grid.ofRows
theorem box27686_19_gram322_left_eq : splitChild? row27686Orientation.signs box27686_19_gram322_run0 0 0 3 7 (-6617968113910) false = box27686_19_gram322_left := by decide +kernel

def box27686_19_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram322_run0 0 0 3 7 (-6617968113910) true).map Grid.toRows)
def box27686_19_gram322_right : Option (Grid 12) := box27686_19_gram322_rightRows.map Grid.ofRows
theorem box27686_19_gram322_right_eq : splitChild? row27686Orientation.signs box27686_19_gram322_run0 0 0 3 7 (-6617968113910) true = box27686_19_gram322_right := by decide +kernel

theorem box27686_19_gram347_run : box27686_19_gram235_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram235_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram235_right

def box27686_19_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram235_right 0 0 3 7 (-30406880371882) false).map Grid.toRows)
def box27686_19_gram347_left : Option (Grid 12) := box27686_19_gram347_leftRows.map Grid.ofRows
theorem box27686_19_gram347_left_eq : splitChild? row27686Orientation.signs box27686_19_gram235_right 0 0 3 7 (-30406880371882) false = box27686_19_gram347_left := by decide +kernel

def box27686_19_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram235_right 0 0 3 7 (-30406880371882) true).map Grid.toRows)
def box27686_19_gram347_right : Option (Grid 12) := box27686_19_gram347_rightRows.map Grid.ofRows
theorem box27686_19_gram347_right_eq : splitChild? row27686Orientation.signs box27686_19_gram235_right 0 0 3 7 (-30406880371882) true = box27686_19_gram347_right := by decide +kernel

def box27686_19_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram347_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_19_gram361_run0 : Option (Grid 12) := box27686_19_gram361_run0Rows.map Grid.ofRows
theorem box27686_19_gram361_run0_eq : (box27686_19_gram347_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_19_gram361_run0 := by decide +kernel

theorem box27686_19_gram361_run : box27686_19_gram347_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_19_gram361_run0 :=
  box27686_19_gram361_run0_eq

def box27686_19_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram361_run0 0 0 1 7 (-69766550867537) false).map Grid.toRows)
def box27686_19_gram361_left : Option (Grid 12) := box27686_19_gram361_leftRows.map Grid.ofRows
theorem box27686_19_gram361_left_eq : splitChild? row27686Orientation.signs box27686_19_gram361_run0 0 0 1 7 (-69766550867537) false = box27686_19_gram361_left := by decide +kernel

def box27686_19_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram361_run0 0 0 1 7 (-69766550867537) true).map Grid.toRows)
def box27686_19_gram361_right : Option (Grid 12) := box27686_19_gram361_rightRows.map Grid.ofRows
theorem box27686_19_gram361_right_eq : splitChild? row27686Orientation.signs box27686_19_gram361_run0 0 0 1 7 (-69766550867537) true = box27686_19_gram361_right := by decide +kernel

theorem box27686_19_gram362_run : box27686_19_gram361_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram361_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram361_left

def box27686_19_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram361_left 0 0 1 10 (161577011761072) false).map Grid.toRows)
def box27686_19_gram362_left : Option (Grid 12) := box27686_19_gram362_leftRows.map Grid.ofRows
theorem box27686_19_gram362_left_eq : splitChild? row27686Orientation.signs box27686_19_gram361_left 0 0 1 10 (161577011761072) false = box27686_19_gram362_left := by decide +kernel

def box27686_19_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram361_left 0 0 1 10 (161577011761072) true).map Grid.toRows)
def box27686_19_gram362_right : Option (Grid 12) := box27686_19_gram362_rightRows.map Grid.ofRows
theorem box27686_19_gram362_right_eq : splitChild? row27686Orientation.signs box27686_19_gram361_left 0 0 1 10 (161577011761072) true = box27686_19_gram362_right := by decide +kernel

def box27686_19_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram362_left.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
def box27686_19_gram363_run0 : Option (Grid 12) := box27686_19_gram363_run0Rows.map Grid.ofRows
theorem box27686_19_gram363_run0_eq : (box27686_19_gram362_left.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_19_gram363_run0 := by decide +kernel

theorem box27686_19_gram363_run : box27686_19_gram362_left.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_19_gram363_run0 :=
  box27686_19_gram363_run0_eq

def box27686_19_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram363_run0 0 0 3 7 (-6617968113910) false).map Grid.toRows)
def box27686_19_gram363_left : Option (Grid 12) := box27686_19_gram363_leftRows.map Grid.ofRows
theorem box27686_19_gram363_left_eq : splitChild? row27686Orientation.signs box27686_19_gram363_run0 0 0 3 7 (-6617968113910) false = box27686_19_gram363_left := by decide +kernel

def box27686_19_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram363_run0 0 0 3 7 (-6617968113910) true).map Grid.toRows)
def box27686_19_gram363_right : Option (Grid 12) := box27686_19_gram363_rightRows.map Grid.ofRows
theorem box27686_19_gram363_right_eq : splitChild? row27686Orientation.signs box27686_19_gram363_run0 0 0 3 7 (-6617968113910) true = box27686_19_gram363_right := by decide +kernel

def box27686_19_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram363_left.bind (run row27686Orientation.signs 1 0x4375))).map Grid.toRows)
def box27686_19_gram364_run0 : Option (Grid 12) := box27686_19_gram364_run0Rows.map Grid.ofRows
theorem box27686_19_gram364_run0_eq : (box27686_19_gram363_left.bind (run row27686Orientation.signs 1 0x4375)) = box27686_19_gram364_run0 := by decide +kernel

theorem box27686_19_gram364_run : box27686_19_gram363_left.bind (run row27686Orientation.signs 1 0x4375) = box27686_19_gram364_run0 :=
  box27686_19_gram364_run0_eq

def box27686_19_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram364_run0 0 0 1 7 (-92719166090921) false).map Grid.toRows)
def box27686_19_gram364_left : Option (Grid 12) := box27686_19_gram364_leftRows.map Grid.ofRows
theorem box27686_19_gram364_left_eq : splitChild? row27686Orientation.signs box27686_19_gram364_run0 0 0 1 7 (-92719166090921) false = box27686_19_gram364_left := by decide +kernel

def box27686_19_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram364_run0 0 0 1 7 (-92719166090921) true).map Grid.toRows)
def box27686_19_gram364_right : Option (Grid 12) := box27686_19_gram364_rightRows.map Grid.ofRows
theorem box27686_19_gram364_right_eq : splitChild? row27686Orientation.signs box27686_19_gram364_run0 0 0 1 7 (-92719166090921) true = box27686_19_gram364_right := by decide +kernel

def box27686_19_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram364_left.bind (run row27686Orientation.signs 8 0x91409230a941954140313270a4714371))).map Grid.toRows)
def box27686_19_gram365_run0 : Option (Grid 12) := box27686_19_gram365_run0Rows.map Grid.ofRows
theorem box27686_19_gram365_run0_eq : (box27686_19_gram364_left.bind (run row27686Orientation.signs 8 0x91409230a941954140313270a4714371)) = box27686_19_gram365_run0 := by decide +kernel

theorem box27686_19_gram365_run : box27686_19_gram364_left.bind (run row27686Orientation.signs 8 0x91409230a941954140313270a4714371) = box27686_19_gram365_run0 :=
  box27686_19_gram365_run0_eq

def box27686_19_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram365_run0 0 0 1 10 (138624396537688) false).map Grid.toRows)
def box27686_19_gram365_left : Option (Grid 12) := box27686_19_gram365_leftRows.map Grid.ofRows
theorem box27686_19_gram365_left_eq : splitChild? row27686Orientation.signs box27686_19_gram365_run0 0 0 1 10 (138624396537688) false = box27686_19_gram365_left := by decide +kernel

def box27686_19_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram365_run0 0 0 1 10 (138624396537688) true).map Grid.toRows)
def box27686_19_gram365_right : Option (Grid 12) := box27686_19_gram365_rightRows.map Grid.ofRows
theorem box27686_19_gram365_right_eq : splitChild? row27686Orientation.signs box27686_19_gram365_run0 0 0 1 10 (138624396537688) true = box27686_19_gram365_right := by decide +kernel

def box27686_19_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram364_right.bind (run row27686Orientation.signs 9 0x9230954132704375a97475a1a47197317031))).map Grid.toRows)
def box27686_19_gram402_run0 : Option (Grid 12) := box27686_19_gram402_run0Rows.map Grid.ofRows
theorem box27686_19_gram402_run0_eq : (box27686_19_gram364_right.bind (run row27686Orientation.signs 9 0x9230954132704375a97475a1a47197317031)) = box27686_19_gram402_run0 := by decide +kernel

theorem box27686_19_gram402_run : box27686_19_gram364_right.bind (run row27686Orientation.signs 9 0x9230954132704375a97475a1a47197317031) = box27686_19_gram402_run0 :=
  box27686_19_gram402_run0_eq

def box27686_19_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram402_run0 0 0 1 10 (138624396537688) false).map Grid.toRows)
def box27686_19_gram402_left : Option (Grid 12) := box27686_19_gram402_leftRows.map Grid.ofRows
theorem box27686_19_gram402_left_eq : splitChild? row27686Orientation.signs box27686_19_gram402_run0 0 0 1 10 (138624396537688) false = box27686_19_gram402_left := by decide +kernel

def box27686_19_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram402_run0 0 0 1 10 (138624396537688) true).map Grid.toRows)
def box27686_19_gram402_right : Option (Grid 12) := box27686_19_gram402_rightRows.map Grid.ofRows
theorem box27686_19_gram402_right_eq : splitChild? row27686Orientation.signs box27686_19_gram402_run0 0 0 1 10 (138624396537688) true = box27686_19_gram402_right := by decide +kernel

def box27686_19_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram402_left.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
def box27686_19_gram403_run0 : Option (Grid 12) := box27686_19_gram403_run0Rows.map Grid.ofRows
theorem box27686_19_gram403_run0_eq : (box27686_19_gram402_left.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_19_gram403_run0 := by decide +kernel

theorem box27686_19_gram403_run : box27686_19_gram402_left.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_19_gram403_run0 :=
  box27686_19_gram403_run0_eq

def box27686_19_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram403_run0 0 0 3 7 (-18512424242896) false).map Grid.toRows)
def box27686_19_gram403_left : Option (Grid 12) := box27686_19_gram403_leftRows.map Grid.ofRows
theorem box27686_19_gram403_left_eq : splitChild? row27686Orientation.signs box27686_19_gram403_run0 0 0 3 7 (-18512424242896) false = box27686_19_gram403_left := by decide +kernel

def box27686_19_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram403_run0 0 0 3 7 (-18512424242896) true).map Grid.toRows)
def box27686_19_gram403_right : Option (Grid 12) := box27686_19_gram403_rightRows.map Grid.ofRows
theorem box27686_19_gram403_right_eq : splitChild? row27686Orientation.signs box27686_19_gram403_run0 0 0 3 7 (-18512424242896) true = box27686_19_gram403_right := by decide +kernel

theorem box27686_19_gram435_run : box27686_19_gram363_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram363_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram363_right

def box27686_19_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram363_right 0 0 1 7 (-92719166090921) false).map Grid.toRows)
def box27686_19_gram435_left : Option (Grid 12) := box27686_19_gram435_leftRows.map Grid.ofRows
theorem box27686_19_gram435_left_eq : splitChild? row27686Orientation.signs box27686_19_gram363_right 0 0 1 7 (-92719166090921) false = box27686_19_gram435_left := by decide +kernel

def box27686_19_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram363_right 0 0 1 7 (-92719166090921) true).map Grid.toRows)
def box27686_19_gram435_right : Option (Grid 12) := box27686_19_gram435_rightRows.map Grid.ofRows
theorem box27686_19_gram435_right_eq : splitChild? row27686Orientation.signs box27686_19_gram363_right 0 0 1 7 (-92719166090921) true = box27686_19_gram435_right := by decide +kernel

def box27686_19_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram435_left.bind (run row27686Orientation.signs 7 0x9230a94195413270437575a1a471))).map Grid.toRows)
def box27686_19_gram436_run0 : Option (Grid 12) := box27686_19_gram436_run0Rows.map Grid.ofRows
theorem box27686_19_gram436_run0_eq : (box27686_19_gram435_left.bind (run row27686Orientation.signs 7 0x9230a94195413270437575a1a471)) = box27686_19_gram436_run0 := by decide +kernel

theorem box27686_19_gram436_run : box27686_19_gram435_left.bind (run row27686Orientation.signs 7 0x9230a94195413270437575a1a471) = box27686_19_gram436_run0 :=
  box27686_19_gram436_run0_eq

def box27686_19_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram436_run0 0 0 1 10 (138624396537688) false).map Grid.toRows)
def box27686_19_gram436_left : Option (Grid 12) := box27686_19_gram436_leftRows.map Grid.ofRows
theorem box27686_19_gram436_left_eq : splitChild? row27686Orientation.signs box27686_19_gram436_run0 0 0 1 10 (138624396537688) false = box27686_19_gram436_left := by decide +kernel

def box27686_19_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram436_run0 0 0 1 10 (138624396537688) true).map Grid.toRows)
def box27686_19_gram436_right : Option (Grid 12) := box27686_19_gram436_rightRows.map Grid.ofRows
theorem box27686_19_gram436_right_eq : splitChild? row27686Orientation.signs box27686_19_gram436_run0 0 0 1 10 (138624396537688) true = box27686_19_gram436_right := by decide +kernel

def box27686_19_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram436_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_19_gram450_run0 : Option (Grid 12) := box27686_19_gram450_run0Rows.map Grid.ofRows
theorem box27686_19_gram450_run0_eq : (box27686_19_gram436_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_19_gram450_run0 := by decide +kernel

theorem box27686_19_gram450_run : box27686_19_gram436_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_19_gram450_run0 :=
  box27686_19_gram450_run0_eq

def box27686_19_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram450_run0 0 0 3 7 (5276488015076) false).map Grid.toRows)
def box27686_19_gram450_left : Option (Grid 12) := box27686_19_gram450_leftRows.map Grid.ofRows
theorem box27686_19_gram450_left_eq : splitChild? row27686Orientation.signs box27686_19_gram450_run0 0 0 3 7 (5276488015076) false = box27686_19_gram450_left := by decide +kernel

def box27686_19_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram450_run0 0 0 3 7 (5276488015076) true).map Grid.toRows)
def box27686_19_gram450_right : Option (Grid 12) := box27686_19_gram450_rightRows.map Grid.ofRows
theorem box27686_19_gram450_right_eq : splitChild? row27686Orientation.signs box27686_19_gram450_run0 0 0 3 7 (5276488015076) true = box27686_19_gram450_right := by decide +kernel

def box27686_19_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram435_right.bind (run row27686Orientation.signs 6 0x9230954143a7a4715471a371))).map Grid.toRows)
def box27686_19_gram479_run0 : Option (Grid 12) := box27686_19_gram479_run0Rows.map Grid.ofRows
theorem box27686_19_gram479_run0_eq : (box27686_19_gram435_right.bind (run row27686Orientation.signs 6 0x9230954143a7a4715471a371)) = box27686_19_gram479_run0 := by decide +kernel

theorem box27686_19_gram479_run : box27686_19_gram435_right.bind (run row27686Orientation.signs 6 0x9230954143a7a4715471a371) = box27686_19_gram479_run0 :=
  box27686_19_gram479_run0_eq

def box27686_19_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram479_run0 0 0 1 10 (138624396537688) false).map Grid.toRows)
def box27686_19_gram479_left : Option (Grid 12) := box27686_19_gram479_leftRows.map Grid.ofRows
theorem box27686_19_gram479_left_eq : splitChild? row27686Orientation.signs box27686_19_gram479_run0 0 0 1 10 (138624396537688) false = box27686_19_gram479_left := by decide +kernel

def box27686_19_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram479_run0 0 0 1 10 (138624396537688) true).map Grid.toRows)
def box27686_19_gram479_right : Option (Grid 12) := box27686_19_gram479_rightRows.map Grid.ofRows
theorem box27686_19_gram479_right_eq : splitChild? row27686Orientation.signs box27686_19_gram479_run0 0 0 1 10 (138624396537688) true = box27686_19_gram479_right := by decide +kernel

def box27686_19_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram479_left.bind (run row27686Orientation.signs 1 0xa941))).map Grid.toRows)
def box27686_19_gram480_run0 : Option (Grid 12) := box27686_19_gram480_run0Rows.map Grid.ofRows
theorem box27686_19_gram480_run0_eq : (box27686_19_gram479_left.bind (run row27686Orientation.signs 1 0xa941)) = box27686_19_gram480_run0 := by decide +kernel

theorem box27686_19_gram480_run : box27686_19_gram479_left.bind (run row27686Orientation.signs 1 0xa941) = box27686_19_gram480_run0 :=
  box27686_19_gram480_run0_eq

def box27686_19_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram480_run0 0 0 3 7 (5276488015076) false).map Grid.toRows)
def box27686_19_gram480_left : Option (Grid 12) := box27686_19_gram480_leftRows.map Grid.ofRows
theorem box27686_19_gram480_left_eq : splitChild? row27686Orientation.signs box27686_19_gram480_run0 0 0 3 7 (5276488015076) false = box27686_19_gram480_left := by decide +kernel

def box27686_19_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram480_run0 0 0 3 7 (5276488015076) true).map Grid.toRows)
def box27686_19_gram480_right : Option (Grid 12) := box27686_19_gram480_rightRows.map Grid.ofRows
theorem box27686_19_gram480_right_eq : splitChild? row27686Orientation.signs box27686_19_gram480_run0 0 0 3 7 (5276488015076) true = box27686_19_gram480_right := by decide +kernel

def box27686_19_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram479_right.bind (run row27686Orientation.signs 2 0x75a1a931))).map Grid.toRows)
def box27686_19_gram501_run0 : Option (Grid 12) := box27686_19_gram501_run0Rows.map Grid.ofRows
theorem box27686_19_gram501_run0_eq : (box27686_19_gram479_right.bind (run row27686Orientation.signs 2 0x75a1a931)) = box27686_19_gram501_run0 := by decide +kernel

theorem box27686_19_gram501_run : box27686_19_gram479_right.bind (run row27686Orientation.signs 2 0x75a1a931) = box27686_19_gram501_run0 :=
  box27686_19_gram501_run0_eq

def box27686_19_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram501_run0 0 0 3 7 (5276488015076) false).map Grid.toRows)
def box27686_19_gram501_left : Option (Grid 12) := box27686_19_gram501_leftRows.map Grid.ofRows
theorem box27686_19_gram501_left_eq : splitChild? row27686Orientation.signs box27686_19_gram501_run0 0 0 3 7 (5276488015076) false = box27686_19_gram501_left := by decide +kernel

def box27686_19_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram501_run0 0 0 3 7 (5276488015076) true).map Grid.toRows)
def box27686_19_gram501_right : Option (Grid 12) := box27686_19_gram501_rightRows.map Grid.ofRows
theorem box27686_19_gram501_right_eq : splitChild? row27686Orientation.signs box27686_19_gram501_run0 0 0 3 7 (5276488015076) true = box27686_19_gram501_right := by decide +kernel

def box27686_19_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram362_right.bind (run row27686Orientation.signs 3 0x43a7a471a351))).map Grid.toRows)
def box27686_19_gram524_run0 : Option (Grid 12) := box27686_19_gram524_run0Rows.map Grid.ofRows
theorem box27686_19_gram524_run0_eq : (box27686_19_gram362_right.bind (run row27686Orientation.signs 3 0x43a7a471a351)) = box27686_19_gram524_run0 := by decide +kernel

theorem box27686_19_gram524_run : box27686_19_gram362_right.bind (run row27686Orientation.signs 3 0x43a7a471a351) = box27686_19_gram524_run0 :=
  box27686_19_gram524_run0_eq

def box27686_19_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram524_run0 0 0 3 7 (-6617968113910) false).map Grid.toRows)
def box27686_19_gram524_left : Option (Grid 12) := box27686_19_gram524_leftRows.map Grid.ofRows
theorem box27686_19_gram524_left_eq : splitChild? row27686Orientation.signs box27686_19_gram524_run0 0 0 3 7 (-6617968113910) false = box27686_19_gram524_left := by decide +kernel

def box27686_19_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram524_run0 0 0 3 7 (-6617968113910) true).map Grid.toRows)
def box27686_19_gram524_right : Option (Grid 12) := box27686_19_gram524_rightRows.map Grid.ofRows
theorem box27686_19_gram524_right_eq : splitChild? row27686Orientation.signs box27686_19_gram524_run0 0 0 3 7 (-6617968113910) true = box27686_19_gram524_right := by decide +kernel

def box27686_19_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram361_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_19_gram547_run0 : Option (Grid 12) := box27686_19_gram547_run0Rows.map Grid.ofRows
theorem box27686_19_gram547_run0_eq : (box27686_19_gram361_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_19_gram547_run0 := by decide +kernel

theorem box27686_19_gram547_run : box27686_19_gram361_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_19_gram547_run0 :=
  box27686_19_gram547_run0_eq

def box27686_19_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram547_run0 0 0 1 10 (146345177029541) false).map Grid.toRows)
def box27686_19_gram547_left : Option (Grid 12) := box27686_19_gram547_leftRows.map Grid.ofRows
theorem box27686_19_gram547_left_eq : splitChild? row27686Orientation.signs box27686_19_gram547_run0 0 0 1 10 (146345177029541) false = box27686_19_gram547_left := by decide +kernel

def box27686_19_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram547_run0 0 0 1 10 (146345177029541) true).map Grid.toRows)
def box27686_19_gram547_right : Option (Grid 12) := box27686_19_gram547_rightRows.map Grid.ofRows
theorem box27686_19_gram547_right_eq : splitChild? row27686Orientation.signs box27686_19_gram547_run0 0 0 1 10 (146345177029541) true = box27686_19_gram547_right := by decide +kernel

theorem box27686_19_gram548_run : box27686_19_gram547_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram547_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram547_left

def box27686_19_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram547_left 0 0 3 7 (-6617968113910) false).map Grid.toRows)
def box27686_19_gram548_left : Option (Grid 12) := box27686_19_gram548_leftRows.map Grid.ofRows
theorem box27686_19_gram548_left_eq : splitChild? row27686Orientation.signs box27686_19_gram547_left 0 0 3 7 (-6617968113910) false = box27686_19_gram548_left := by decide +kernel

def box27686_19_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram547_left 0 0 3 7 (-6617968113910) true).map Grid.toRows)
def box27686_19_gram548_right : Option (Grid 12) := box27686_19_gram548_rightRows.map Grid.ofRows
theorem box27686_19_gram548_right_eq : splitChild? row27686Orientation.signs box27686_19_gram547_left 0 0 3 7 (-6617968113910) true = box27686_19_gram548_right := by decide +kernel

def box27686_19_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram548_right.bind (run row27686Orientation.signs 14 0x21303210217375a13210217321303210217392302130321021732130))).map Grid.toRows)
def box27686_19_gram558_run0 : Option (Grid 12) := box27686_19_gram558_run0Rows.map Grid.ofRows
theorem box27686_19_gram558_run0_eq : (box27686_19_gram548_right.bind (run row27686Orientation.signs 14 0x21303210217375a13210217321303210217392302130321021732130)) = box27686_19_gram558_run0 := by decide +kernel

theorem box27686_19_gram558_run : box27686_19_gram548_right.bind (run row27686Orientation.signs 14 0x21303210217375a13210217321303210217392302130321021732130) = box27686_19_gram558_run0 :=
  box27686_19_gram558_run0_eq

def box27686_19_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram558_run0 0 0 1 7 (-48485691125394) false).map Grid.toRows)
def box27686_19_gram558_left : Option (Grid 12) := box27686_19_gram558_leftRows.map Grid.ofRows
theorem box27686_19_gram558_left_eq : splitChild? row27686Orientation.signs box27686_19_gram558_run0 0 0 1 7 (-48485691125394) false = box27686_19_gram558_left := by decide +kernel

def box27686_19_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram558_run0 0 0 1 7 (-48485691125394) true).map Grid.toRows)
def box27686_19_gram558_right : Option (Grid 12) := box27686_19_gram558_rightRows.map Grid.ofRows
theorem box27686_19_gram558_right_eq : splitChild? row27686Orientation.signs box27686_19_gram558_run0 0 0 1 7 (-48485691125394) true = box27686_19_gram558_right := by decide +kernel

def box27686_19_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram558_left.bind (run row27686Orientation.signs 5 0xa94143a76372a471a371))).map Grid.toRows)
def box27686_19_gram559_run0 : Option (Grid 12) := box27686_19_gram559_run0Rows.map Grid.ofRows
theorem box27686_19_gram559_run0_eq : (box27686_19_gram558_left.bind (run row27686Orientation.signs 5 0xa94143a76372a471a371)) = box27686_19_gram559_run0 := by decide +kernel

theorem box27686_19_gram559_run : box27686_19_gram558_left.bind (run row27686Orientation.signs 5 0xa94143a76372a471a371) = box27686_19_gram559_run0 :=
  box27686_19_gram559_run0_eq

def box27686_19_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram559_run0 0 0 1 10 (131008479171922) false).map Grid.toRows)
def box27686_19_gram559_left : Option (Grid 12) := box27686_19_gram559_leftRows.map Grid.ofRows
theorem box27686_19_gram559_left_eq : splitChild? row27686Orientation.signs box27686_19_gram559_run0 0 0 1 10 (131008479171922) false = box27686_19_gram559_left := by decide +kernel

def box27686_19_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram559_run0 0 0 1 10 (131008479171922) true).map Grid.toRows)
def box27686_19_gram559_right : Option (Grid 12) := box27686_19_gram559_rightRows.map Grid.ofRows
theorem box27686_19_gram559_right_eq : splitChild? row27686Orientation.signs box27686_19_gram559_run0 0 0 1 10 (131008479171922) true = box27686_19_gram559_right := by decide +kernel

theorem box27686_19_gram584_run : box27686_19_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram0_right

def box27686_19_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram0_right 0 0 3 7 (112326593175952) false).map Grid.toRows)
def box27686_19_gram584_left : Option (Grid 12) := box27686_19_gram584_leftRows.map Grid.ofRows
theorem box27686_19_gram584_left_eq : splitChild? row27686Orientation.signs box27686_19_gram0_right 0 0 3 7 (112326593175952) false = box27686_19_gram584_left := by decide +kernel

def box27686_19_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram0_right 0 0 3 7 (112326593175952) true).map Grid.toRows)
def box27686_19_gram584_right : Option (Grid 12) := box27686_19_gram584_rightRows.map Grid.ofRows
theorem box27686_19_gram584_right_eq : splitChild? row27686Orientation.signs box27686_19_gram0_right 0 0 3 7 (112326593175952) true = box27686_19_gram584_right := by decide +kernel

theorem box27686_19_gram585_run : box27686_19_gram584_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram584_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram584_left

def box27686_19_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram584_left 0 0 1 7 (-115671781314305) false).map Grid.toRows)
def box27686_19_gram585_left : Option (Grid 12) := box27686_19_gram585_leftRows.map Grid.ofRows
theorem box27686_19_gram585_left_eq : splitChild? row27686Orientation.signs box27686_19_gram584_left 0 0 1 7 (-115671781314305) false = box27686_19_gram585_left := by decide +kernel

def box27686_19_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram584_left 0 0 1 7 (-115671781314305) true).map Grid.toRows)
def box27686_19_gram585_right : Option (Grid 12) := box27686_19_gram585_rightRows.map Grid.ofRows
theorem box27686_19_gram585_right_eq : splitChild? row27686Orientation.signs box27686_19_gram584_left 0 0 1 7 (-115671781314305) true = box27686_19_gram585_right := by decide +kernel

def box27686_19_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram585_left.bind (run row27686Orientation.signs 7 0x3210213032102130917432717531))).map Grid.toRows)
def box27686_19_gram586_run0 : Option (Grid 12) := box27686_19_gram586_run0Rows.map Grid.ofRows
theorem box27686_19_gram586_run0_eq : (box27686_19_gram585_left.bind (run row27686Orientation.signs 7 0x3210213032102130917432717531)) = box27686_19_gram586_run0 := by decide +kernel

theorem box27686_19_gram586_run : box27686_19_gram585_left.bind (run row27686Orientation.signs 7 0x3210213032102130917432717531) = box27686_19_gram586_run0 :=
  box27686_19_gram586_run0_eq

def box27686_19_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram586_run0 0 0 1 10 (115671781314304) false).map Grid.toRows)
def box27686_19_gram586_left : Option (Grid 12) := box27686_19_gram586_leftRows.map Grid.ofRows
theorem box27686_19_gram586_left_eq : splitChild? row27686Orientation.signs box27686_19_gram586_run0 0 0 1 10 (115671781314304) false = box27686_19_gram586_left := by decide +kernel

def box27686_19_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram586_run0 0 0 1 10 (115671781314304) true).map Grid.toRows)
def box27686_19_gram586_right : Option (Grid 12) := box27686_19_gram586_rightRows.map Grid.ofRows
theorem box27686_19_gram586_right_eq : splitChild? row27686Orientation.signs box27686_19_gram586_run0 0 0 1 10 (115671781314304) true = box27686_19_gram586_right := by decide +kernel

theorem box27686_19_gram655_run : box27686_19_gram585_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram585_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram585_right

def box27686_19_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram585_right 0 0 1 10 (115671781314304) false).map Grid.toRows)
def box27686_19_gram655_left : Option (Grid 12) := box27686_19_gram655_leftRows.map Grid.ofRows
theorem box27686_19_gram655_left_eq : splitChild? row27686Orientation.signs box27686_19_gram585_right 0 0 1 10 (115671781314304) false = box27686_19_gram655_left := by decide +kernel

def box27686_19_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram585_right 0 0 1 10 (115671781314304) true).map Grid.toRows)
def box27686_19_gram655_right : Option (Grid 12) := box27686_19_gram655_rightRows.map Grid.ofRows
theorem box27686_19_gram655_right_eq : splitChild? row27686Orientation.signs box27686_19_gram585_right 0 0 1 10 (115671781314304) true = box27686_19_gram655_right := by decide +kernel

theorem box27686_19_gram656_run : box27686_19_gram655_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram655_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram655_left

def box27686_19_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram655_left 0 0 3 7 (64748768660007) false).map Grid.toRows)
def box27686_19_gram656_left : Option (Grid 12) := box27686_19_gram656_leftRows.map Grid.ofRows
theorem box27686_19_gram656_left_eq : splitChild? row27686Orientation.signs box27686_19_gram655_left 0 0 3 7 (64748768660007) false = box27686_19_gram656_left := by decide +kernel

def box27686_19_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram655_left 0 0 3 7 (64748768660007) true).map Grid.toRows)
def box27686_19_gram656_right : Option (Grid 12) := box27686_19_gram656_rightRows.map Grid.ofRows
theorem box27686_19_gram656_right_eq : splitChild? row27686Orientation.signs box27686_19_gram655_left 0 0 3 7 (64748768660007) true = box27686_19_gram656_right := by decide +kernel

theorem box27686_19_gram657_run : box27686_19_gram656_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram656_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram656_left

def box27686_19_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram656_left 0 0 1 7 (-69766550867537) false).map Grid.toRows)
def box27686_19_gram657_left : Option (Grid 12) := box27686_19_gram657_leftRows.map Grid.ofRows
theorem box27686_19_gram657_left_eq : splitChild? row27686Orientation.signs box27686_19_gram656_left 0 0 1 7 (-69766550867537) false = box27686_19_gram657_left := by decide +kernel

def box27686_19_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram656_left 0 0 1 7 (-69766550867537) true).map Grid.toRows)
def box27686_19_gram657_right : Option (Grid 12) := box27686_19_gram657_rightRows.map Grid.ofRows
theorem box27686_19_gram657_right_eq : splitChild? row27686Orientation.signs box27686_19_gram656_left 0 0 1 7 (-69766550867537) true = box27686_19_gram657_right := by decide +kernel

theorem box27686_19_gram719_run : box27686_19_gram657_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram657_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram657_right

def box27686_19_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram657_right 0 0 1 10 (69766550867536) false).map Grid.toRows)
def box27686_19_gram719_left : Option (Grid 12) := box27686_19_gram719_leftRows.map Grid.ofRows
theorem box27686_19_gram719_left_eq : splitChild? row27686Orientation.signs box27686_19_gram657_right 0 0 1 10 (69766550867536) false = box27686_19_gram719_left := by decide +kernel

def box27686_19_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram657_right 0 0 1 10 (69766550867536) true).map Grid.toRows)
def box27686_19_gram719_right : Option (Grid 12) := box27686_19_gram719_rightRows.map Grid.ofRows
theorem box27686_19_gram719_right_eq : splitChild? row27686Orientation.signs box27686_19_gram657_right 0 0 1 10 (69766550867536) true = box27686_19_gram719_right := by decide +kernel

theorem box27686_19_gram720_run : box27686_19_gram719_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram719_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram719_left

def box27686_19_gram720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram719_left 0 0 3 7 (40959856402035) false).map Grid.toRows)
def box27686_19_gram720_left : Option (Grid 12) := box27686_19_gram720_leftRows.map Grid.ofRows
theorem box27686_19_gram720_left_eq : splitChild? row27686Orientation.signs box27686_19_gram719_left 0 0 3 7 (40959856402035) false = box27686_19_gram720_left := by decide +kernel

def box27686_19_gram720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram719_left 0 0 3 7 (40959856402035) true).map Grid.toRows)
def box27686_19_gram720_right : Option (Grid 12) := box27686_19_gram720_rightRows.map Grid.ofRows
theorem box27686_19_gram720_right_eq : splitChild? row27686Orientation.signs box27686_19_gram719_left 0 0 3 7 (40959856402035) true = box27686_19_gram720_right := by decide +kernel

theorem box27686_19_gram747_run : box27686_19_gram719_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram719_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram719_right

def box27686_19_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram719_right 0 0 3 7 (40959856402035) false).map Grid.toRows)
def box27686_19_gram747_left : Option (Grid 12) := box27686_19_gram747_leftRows.map Grid.ofRows
theorem box27686_19_gram747_left_eq : splitChild? row27686Orientation.signs box27686_19_gram719_right 0 0 3 7 (40959856402035) false = box27686_19_gram747_left := by decide +kernel

def box27686_19_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram719_right 0 0 3 7 (40959856402035) true).map Grid.toRows)
def box27686_19_gram747_right : Option (Grid 12) := box27686_19_gram747_rightRows.map Grid.ofRows
theorem box27686_19_gram747_right_eq : splitChild? row27686Orientation.signs box27686_19_gram719_right 0 0 3 7 (40959856402035) true = box27686_19_gram747_right := by decide +kernel

def box27686_19_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram747_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_19_gram748_run0 : Option (Grid 12) := box27686_19_gram748_run0Rows.map Grid.ofRows
theorem box27686_19_gram748_run0_eq : (box27686_19_gram747_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_19_gram748_run0 := by decide +kernel

theorem box27686_19_gram748_run : box27686_19_gram747_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_19_gram748_run0 :=
  box27686_19_gram748_run0_eq

def box27686_19_gram748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram748_run0 0 0 1 7 (-46813935644153) false).map Grid.toRows)
def box27686_19_gram748_left : Option (Grid 12) := box27686_19_gram748_leftRows.map Grid.ofRows
theorem box27686_19_gram748_left_eq : splitChild? row27686Orientation.signs box27686_19_gram748_run0 0 0 1 7 (-46813935644153) false = box27686_19_gram748_left := by decide +kernel

def box27686_19_gram748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram748_run0 0 0 1 7 (-46813935644153) true).map Grid.toRows)
def box27686_19_gram748_right : Option (Grid 12) := box27686_19_gram748_rightRows.map Grid.ofRows
theorem box27686_19_gram748_right_eq : splitChild? row27686Orientation.signs box27686_19_gram748_run0 0 0 1 7 (-46813935644153) true = box27686_19_gram748_right := by decide +kernel

theorem box27686_19_gram771_run : box27686_19_gram747_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram747_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram747_right

def box27686_19_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram747_right 0 0 1 7 (-46813935644153) false).map Grid.toRows)
def box27686_19_gram771_left : Option (Grid 12) := box27686_19_gram771_leftRows.map Grid.ofRows
theorem box27686_19_gram771_left_eq : splitChild? row27686Orientation.signs box27686_19_gram747_right 0 0 1 7 (-46813935644153) false = box27686_19_gram771_left := by decide +kernel

def box27686_19_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram747_right 0 0 1 7 (-46813935644153) true).map Grid.toRows)
def box27686_19_gram771_right : Option (Grid 12) := box27686_19_gram771_rightRows.map Grid.ofRows
theorem box27686_19_gram771_right_eq : splitChild? row27686Orientation.signs box27686_19_gram747_right 0 0 1 7 (-46813935644153) true = box27686_19_gram771_right := by decide +kernel

def box27686_19_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram771_right.bind (run row27686Orientation.signs 1 0x2130))).map Grid.toRows)
def box27686_19_gram787_run0 : Option (Grid 12) := box27686_19_gram787_run0Rows.map Grid.ofRows
theorem box27686_19_gram787_run0_eq : (box27686_19_gram771_right.bind (run row27686Orientation.signs 1 0x2130)) = box27686_19_gram787_run0 := by decide +kernel

theorem box27686_19_gram787_run : box27686_19_gram771_right.bind (run row27686Orientation.signs 1 0x2130) = box27686_19_gram787_run0 :=
  box27686_19_gram787_run0_eq

def box27686_19_gram787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram787_run0 0 0 1 10 (92719166090920) false).map Grid.toRows)
def box27686_19_gram787_left : Option (Grid 12) := box27686_19_gram787_leftRows.map Grid.ofRows
theorem box27686_19_gram787_left_eq : splitChild? row27686Orientation.signs box27686_19_gram787_run0 0 0 1 10 (92719166090920) false = box27686_19_gram787_left := by decide +kernel

def box27686_19_gram787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram787_run0 0 0 1 10 (92719166090920) true).map Grid.toRows)
def box27686_19_gram787_right : Option (Grid 12) := box27686_19_gram787_rightRows.map Grid.ofRows
theorem box27686_19_gram787_right_eq : splitChild? row27686Orientation.signs box27686_19_gram787_run0 0 0 1 10 (92719166090920) true = box27686_19_gram787_right := by decide +kernel

theorem box27686_19_gram806_run : box27686_19_gram656_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram656_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram656_right

def box27686_19_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram656_right 0 0 1 7 (-69766550867537) false).map Grid.toRows)
def box27686_19_gram806_left : Option (Grid 12) := box27686_19_gram806_leftRows.map Grid.ofRows
theorem box27686_19_gram806_left_eq : splitChild? row27686Orientation.signs box27686_19_gram656_right 0 0 1 7 (-69766550867537) false = box27686_19_gram806_left := by decide +kernel

def box27686_19_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram656_right 0 0 1 7 (-69766550867537) true).map Grid.toRows)
def box27686_19_gram806_right : Option (Grid 12) := box27686_19_gram806_rightRows.map Grid.ofRows
theorem box27686_19_gram806_right_eq : splitChild? row27686Orientation.signs box27686_19_gram656_right 0 0 1 7 (-69766550867537) true = box27686_19_gram806_right := by decide +kernel

def box27686_19_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram806_right.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
def box27686_19_gram858_run0 : Option (Grid 12) := box27686_19_gram858_run0Rows.map Grid.ofRows
theorem box27686_19_gram858_run0_eq : (box27686_19_gram806_right.bind (run row27686Orientation.signs 1 0x8471)) = box27686_19_gram858_run0 := by decide +kernel

theorem box27686_19_gram858_run : box27686_19_gram806_right.bind (run row27686Orientation.signs 1 0x8471) = box27686_19_gram858_run0 :=
  box27686_19_gram858_run0_eq

def box27686_19_gram858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram858_run0 0 0 1 10 (69766550867536) false).map Grid.toRows)
def box27686_19_gram858_left : Option (Grid 12) := box27686_19_gram858_leftRows.map Grid.ofRows
theorem box27686_19_gram858_left_eq : splitChild? row27686Orientation.signs box27686_19_gram858_run0 0 0 1 10 (69766550867536) false = box27686_19_gram858_left := by decide +kernel

def box27686_19_gram858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram858_run0 0 0 1 10 (69766550867536) true).map Grid.toRows)
def box27686_19_gram858_right : Option (Grid 12) := box27686_19_gram858_rightRows.map Grid.ofRows
theorem box27686_19_gram858_right_eq : splitChild? row27686Orientation.signs box27686_19_gram858_run0 0 0 1 10 (69766550867536) true = box27686_19_gram858_right := by decide +kernel

theorem box27686_19_gram859_run : box27686_19_gram858_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram858_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram858_left

def box27686_19_gram859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram858_left 0 0 3 7 (88537680917979) false).map Grid.toRows)
def box27686_19_gram859_left : Option (Grid 12) := box27686_19_gram859_leftRows.map Grid.ofRows
theorem box27686_19_gram859_left_eq : splitChild? row27686Orientation.signs box27686_19_gram858_left 0 0 3 7 (88537680917979) false = box27686_19_gram859_left := by decide +kernel

def box27686_19_gram859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram858_left 0 0 3 7 (88537680917979) true).map Grid.toRows)
def box27686_19_gram859_right : Option (Grid 12) := box27686_19_gram859_rightRows.map Grid.ofRows
theorem box27686_19_gram859_right_eq : splitChild? row27686Orientation.signs box27686_19_gram858_left 0 0 3 7 (88537680917979) true = box27686_19_gram859_right := by decide +kernel

theorem box27686_19_gram860_run : box27686_19_gram859_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram859_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram859_left

def box27686_19_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram859_left 0 0 1 7 (-46813935644153) false).map Grid.toRows)
def box27686_19_gram860_left : Option (Grid 12) := box27686_19_gram860_leftRows.map Grid.ofRows
theorem box27686_19_gram860_left_eq : splitChild? row27686Orientation.signs box27686_19_gram859_left 0 0 1 7 (-46813935644153) false = box27686_19_gram860_left := by decide +kernel

def box27686_19_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram859_left 0 0 1 7 (-46813935644153) true).map Grid.toRows)
def box27686_19_gram860_right : Option (Grid 12) := box27686_19_gram860_rightRows.map Grid.ofRows
theorem box27686_19_gram860_right_eq : splitChild? row27686Orientation.signs box27686_19_gram859_left 0 0 1 7 (-46813935644153) true = box27686_19_gram860_right := by decide +kernel

theorem box27686_19_gram862_run : box27686_19_gram860_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram860_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram860_right

def box27686_19_gram862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram860_right 0 0 1 10 (46813935644152) false).map Grid.toRows)
def box27686_19_gram862_left : Option (Grid 12) := box27686_19_gram862_leftRows.map Grid.ofRows
theorem box27686_19_gram862_left_eq : splitChild? row27686Orientation.signs box27686_19_gram860_right 0 0 1 10 (46813935644152) false = box27686_19_gram862_left := by decide +kernel

def box27686_19_gram862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram860_right 0 0 1 10 (46813935644152) true).map Grid.toRows)
def box27686_19_gram862_right : Option (Grid 12) := box27686_19_gram862_rightRows.map Grid.ofRows
theorem box27686_19_gram862_right_eq : splitChild? row27686Orientation.signs box27686_19_gram860_right 0 0 1 10 (46813935644152) true = box27686_19_gram862_right := by decide +kernel

theorem box27686_19_gram887_run : box27686_19_gram859_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram859_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram859_right

def box27686_19_gram887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram859_right 0 0 1 7 (-46813935644153) false).map Grid.toRows)
def box27686_19_gram887_left : Option (Grid 12) := box27686_19_gram887_leftRows.map Grid.ofRows
theorem box27686_19_gram887_left_eq : splitChild? row27686Orientation.signs box27686_19_gram859_right 0 0 1 7 (-46813935644153) false = box27686_19_gram887_left := by decide +kernel

def box27686_19_gram887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram859_right 0 0 1 7 (-46813935644153) true).map Grid.toRows)
def box27686_19_gram887_right : Option (Grid 12) := box27686_19_gram887_rightRows.map Grid.ofRows
theorem box27686_19_gram887_right_eq : splitChild? row27686Orientation.signs box27686_19_gram859_right 0 0 1 7 (-46813935644153) true = box27686_19_gram887_right := by decide +kernel

def box27686_19_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram887_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_19_gram889_run0 : Option (Grid 12) := box27686_19_gram889_run0Rows.map Grid.ofRows
theorem box27686_19_gram889_run0_eq : (box27686_19_gram887_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_19_gram889_run0 := by decide +kernel

theorem box27686_19_gram889_run : box27686_19_gram887_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_19_gram889_run0 :=
  box27686_19_gram889_run0_eq

def box27686_19_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram889_run0 0 0 1 10 (46813935644152) false).map Grid.toRows)
def box27686_19_gram889_left : Option (Grid 12) := box27686_19_gram889_leftRows.map Grid.ofRows
theorem box27686_19_gram889_left_eq : splitChild? row27686Orientation.signs box27686_19_gram889_run0 0 0 1 10 (46813935644152) false = box27686_19_gram889_left := by decide +kernel

def box27686_19_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram889_run0 0 0 1 10 (46813935644152) true).map Grid.toRows)
def box27686_19_gram889_right : Option (Grid 12) := box27686_19_gram889_rightRows.map Grid.ofRows
theorem box27686_19_gram889_right_eq : splitChild? row27686Orientation.signs box27686_19_gram889_run0 0 0 1 10 (46813935644152) true = box27686_19_gram889_right := by decide +kernel

def box27686_19_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram889_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_19_gram899_run0 : Option (Grid 12) := box27686_19_gram899_run0Rows.map Grid.ofRows
theorem box27686_19_gram899_run0_eq : (box27686_19_gram889_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_19_gram899_run0 := by decide +kernel

theorem box27686_19_gram899_run : box27686_19_gram889_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_19_gram899_run0 :=
  box27686_19_gram899_run0_eq

def box27686_19_gram899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram899_run0 0 0 3 7 (100432137046965) false).map Grid.toRows)
def box27686_19_gram899_left : Option (Grid 12) := box27686_19_gram899_leftRows.map Grid.ofRows
theorem box27686_19_gram899_left_eq : splitChild? row27686Orientation.signs box27686_19_gram899_run0 0 0 3 7 (100432137046965) false = box27686_19_gram899_left := by decide +kernel

def box27686_19_gram899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram899_run0 0 0 3 7 (100432137046965) true).map Grid.toRows)
def box27686_19_gram899_right : Option (Grid 12) := box27686_19_gram899_rightRows.map Grid.ofRows
theorem box27686_19_gram899_right_eq : splitChild? row27686Orientation.signs box27686_19_gram899_run0 0 0 3 7 (100432137046965) true = box27686_19_gram899_right := by decide +kernel

theorem box27686_19_gram922_run : box27686_19_gram858_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram858_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram858_right

def box27686_19_gram922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram858_right 0 0 3 7 (88537680917979) false).map Grid.toRows)
def box27686_19_gram922_left : Option (Grid 12) := box27686_19_gram922_leftRows.map Grid.ofRows
theorem box27686_19_gram922_left_eq : splitChild? row27686Orientation.signs box27686_19_gram858_right 0 0 3 7 (88537680917979) false = box27686_19_gram922_left := by decide +kernel

def box27686_19_gram922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram858_right 0 0 3 7 (88537680917979) true).map Grid.toRows)
def box27686_19_gram922_right : Option (Grid 12) := box27686_19_gram922_rightRows.map Grid.ofRows
theorem box27686_19_gram922_right_eq : splitChild? row27686Orientation.signs box27686_19_gram858_right 0 0 3 7 (88537680917979) true = box27686_19_gram922_right := by decide +kernel

theorem box27686_19_gram923_run : box27686_19_gram922_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram922_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram922_left

def box27686_19_gram923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram922_left 0 0 1 7 (-46813935644153) false).map Grid.toRows)
def box27686_19_gram923_left : Option (Grid 12) := box27686_19_gram923_leftRows.map Grid.ofRows
theorem box27686_19_gram923_left_eq : splitChild? row27686Orientation.signs box27686_19_gram922_left 0 0 1 7 (-46813935644153) false = box27686_19_gram923_left := by decide +kernel

def box27686_19_gram923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram922_left 0 0 1 7 (-46813935644153) true).map Grid.toRows)
def box27686_19_gram923_right : Option (Grid 12) := box27686_19_gram923_rightRows.map Grid.ofRows
theorem box27686_19_gram923_right_eq : splitChild? row27686Orientation.signs box27686_19_gram922_left 0 0 1 7 (-46813935644153) true = box27686_19_gram923_right := by decide +kernel

theorem box27686_19_gram935_run : box27686_19_gram923_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram923_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram923_right

def box27686_19_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram923_right 0 0 1 10 (92719166090920) false).map Grid.toRows)
def box27686_19_gram935_left : Option (Grid 12) := box27686_19_gram935_leftRows.map Grid.ofRows
theorem box27686_19_gram935_left_eq : splitChild? row27686Orientation.signs box27686_19_gram923_right 0 0 1 10 (92719166090920) false = box27686_19_gram935_left := by decide +kernel

def box27686_19_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram923_right 0 0 1 10 (92719166090920) true).map Grid.toRows)
def box27686_19_gram935_right : Option (Grid 12) := box27686_19_gram935_rightRows.map Grid.ofRows
theorem box27686_19_gram935_right_eq : splitChild? row27686Orientation.signs box27686_19_gram923_right 0 0 1 10 (92719166090920) true = box27686_19_gram935_right := by decide +kernel

theorem box27686_19_gram953_run : box27686_19_gram935_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram935_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram935_right

def box27686_19_gram953_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram935_right 0 0 3 7 (76643224788993) false).map Grid.toRows)
def box27686_19_gram953_left : Option (Grid 12) := box27686_19_gram953_leftRows.map Grid.ofRows
theorem box27686_19_gram953_left_eq : splitChild? row27686Orientation.signs box27686_19_gram935_right 0 0 3 7 (76643224788993) false = box27686_19_gram953_left := by decide +kernel

def box27686_19_gram953_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram935_right 0 0 3 7 (76643224788993) true).map Grid.toRows)
def box27686_19_gram953_right : Option (Grid 12) := box27686_19_gram953_rightRows.map Grid.ofRows
theorem box27686_19_gram953_right_eq : splitChild? row27686Orientation.signs box27686_19_gram935_right 0 0 3 7 (76643224788993) true = box27686_19_gram953_right := by decide +kernel

theorem box27686_19_gram980_run : box27686_19_gram922_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram922_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram922_right

def box27686_19_gram980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram922_right 0 0 1 7 (-46813935644153) false).map Grid.toRows)
def box27686_19_gram980_left : Option (Grid 12) := box27686_19_gram980_leftRows.map Grid.ofRows
theorem box27686_19_gram980_left_eq : splitChild? row27686Orientation.signs box27686_19_gram922_right 0 0 1 7 (-46813935644153) false = box27686_19_gram980_left := by decide +kernel

def box27686_19_gram980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram922_right 0 0 1 7 (-46813935644153) true).map Grid.toRows)
def box27686_19_gram980_right : Option (Grid 12) := box27686_19_gram980_rightRows.map Grid.ofRows
theorem box27686_19_gram980_right_eq : splitChild? row27686Orientation.signs box27686_19_gram922_right 0 0 1 7 (-46813935644153) true = box27686_19_gram980_right := by decide +kernel

theorem box27686_19_gram996_run : box27686_19_gram980_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram980_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram980_right

def box27686_19_gram996_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram980_right 0 0 1 10 (92719166090920) false).map Grid.toRows)
def box27686_19_gram996_left : Option (Grid 12) := box27686_19_gram996_leftRows.map Grid.ofRows
theorem box27686_19_gram996_left_eq : splitChild? row27686Orientation.signs box27686_19_gram980_right 0 0 1 10 (92719166090920) false = box27686_19_gram996_left := by decide +kernel

def box27686_19_gram996_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram980_right 0 0 1 10 (92719166090920) true).map Grid.toRows)
def box27686_19_gram996_right : Option (Grid 12) := box27686_19_gram996_rightRows.map Grid.ofRows
theorem box27686_19_gram996_right_eq : splitChild? row27686Orientation.signs box27686_19_gram980_right 0 0 1 10 (92719166090920) true = box27686_19_gram996_right := by decide +kernel

def box27686_19_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram996_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
def box27686_19_gram997_run0 : Option (Grid 12) := box27686_19_gram997_run0Rows.map Grid.ofRows
theorem box27686_19_gram997_run0_eq : (box27686_19_gram996_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_19_gram997_run0 := by decide +kernel

theorem box27686_19_gram997_run : box27686_19_gram996_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_19_gram997_run0 :=
  box27686_19_gram997_run0_eq

def box27686_19_gram997_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram997_run0 0 0 3 7 (100432137046965) false).map Grid.toRows)
def box27686_19_gram997_left : Option (Grid 12) := box27686_19_gram997_leftRows.map Grid.ofRows
theorem box27686_19_gram997_left_eq : splitChild? row27686Orientation.signs box27686_19_gram997_run0 0 0 3 7 (100432137046965) false = box27686_19_gram997_left := by decide +kernel

def box27686_19_gram997_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram997_run0 0 0 3 7 (100432137046965) true).map Grid.toRows)
def box27686_19_gram997_right : Option (Grid 12) := box27686_19_gram997_rightRows.map Grid.ofRows
theorem box27686_19_gram997_right_eq : splitChild? row27686Orientation.signs box27686_19_gram997_run0 0 0 3 7 (100432137046965) true = box27686_19_gram997_right := by decide +kernel

def box27686_19_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram997_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
def box27686_19_gram1011_run0 : Option (Grid 12) := box27686_19_gram1011_run0Rows.map Grid.ofRows
theorem box27686_19_gram1011_run0_eq : (box27686_19_gram997_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_19_gram1011_run0 := by decide +kernel

theorem box27686_19_gram1011_run : box27686_19_gram997_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_19_gram1011_run0 :=
  box27686_19_gram1011_run0_eq

def box27686_19_gram1011_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1011_run0 0 0 1 7 (-35337628032461) false).map Grid.toRows)
def box27686_19_gram1011_left : Option (Grid 12) := box27686_19_gram1011_leftRows.map Grid.ofRows
theorem box27686_19_gram1011_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1011_run0 0 0 1 7 (-35337628032461) false = box27686_19_gram1011_left := by decide +kernel

def box27686_19_gram1011_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1011_run0 0 0 1 7 (-35337628032461) true).map Grid.toRows)
def box27686_19_gram1011_right : Option (Grid 12) := box27686_19_gram1011_rightRows.map Grid.ofRows
theorem box27686_19_gram1011_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1011_run0 0 0 1 7 (-35337628032461) true = box27686_19_gram1011_right := by decide +kernel

theorem box27686_19_gram1030_run : box27686_19_gram996_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram996_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram996_right

def box27686_19_gram1030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram996_right 0 0 3 7 (100432137046965) false).map Grid.toRows)
def box27686_19_gram1030_left : Option (Grid 12) := box27686_19_gram1030_leftRows.map Grid.ofRows
theorem box27686_19_gram1030_left_eq : splitChild? row27686Orientation.signs box27686_19_gram996_right 0 0 3 7 (100432137046965) false = box27686_19_gram1030_left := by decide +kernel

def box27686_19_gram1030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram996_right 0 0 3 7 (100432137046965) true).map Grid.toRows)
def box27686_19_gram1030_right : Option (Grid 12) := box27686_19_gram1030_rightRows.map Grid.ofRows
theorem box27686_19_gram1030_right_eq : splitChild? row27686Orientation.signs box27686_19_gram996_right 0 0 3 7 (100432137046965) true = box27686_19_gram1030_right := by decide +kernel

def box27686_19_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1030_left.bind (run row27686Orientation.signs 3 0x923087a3a371))).map Grid.toRows)
def box27686_19_gram1031_run0 : Option (Grid 12) := box27686_19_gram1031_run0Rows.map Grid.ofRows
theorem box27686_19_gram1031_run0_eq : (box27686_19_gram1030_left.bind (run row27686Orientation.signs 3 0x923087a3a371)) = box27686_19_gram1031_run0 := by decide +kernel

theorem box27686_19_gram1031_run : box27686_19_gram1030_left.bind (run row27686Orientation.signs 3 0x923087a3a371) = box27686_19_gram1031_run0 :=
  box27686_19_gram1031_run0_eq

def box27686_19_gram1031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1031_run0 0 0 1 7 (-35337628032461) false).map Grid.toRows)
def box27686_19_gram1031_left : Option (Grid 12) := box27686_19_gram1031_leftRows.map Grid.ofRows
theorem box27686_19_gram1031_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1031_run0 0 0 1 7 (-35337628032461) false = box27686_19_gram1031_left := by decide +kernel

def box27686_19_gram1031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1031_run0 0 0 1 7 (-35337628032461) true).map Grid.toRows)
def box27686_19_gram1031_right : Option (Grid 12) := box27686_19_gram1031_rightRows.map Grid.ofRows
theorem box27686_19_gram1031_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1031_run0 0 0 1 7 (-35337628032461) true = box27686_19_gram1031_right := by decide +kernel

def box27686_19_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1030_right.bind (run row27686Orientation.signs 3 0x923087a3a371))).map Grid.toRows)
def box27686_19_gram1052_run0 : Option (Grid 12) := box27686_19_gram1052_run0Rows.map Grid.ofRows
theorem box27686_19_gram1052_run0_eq : (box27686_19_gram1030_right.bind (run row27686Orientation.signs 3 0x923087a3a371)) = box27686_19_gram1052_run0 := by decide +kernel

theorem box27686_19_gram1052_run : box27686_19_gram1030_right.bind (run row27686Orientation.signs 3 0x923087a3a371) = box27686_19_gram1052_run0 :=
  box27686_19_gram1052_run0_eq

def box27686_19_gram1052_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1052_run0 0 0 1 7 (-35337628032461) false).map Grid.toRows)
def box27686_19_gram1052_left : Option (Grid 12) := box27686_19_gram1052_leftRows.map Grid.ofRows
theorem box27686_19_gram1052_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1052_run0 0 0 1 7 (-35337628032461) false = box27686_19_gram1052_left := by decide +kernel

def box27686_19_gram1052_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1052_run0 0 0 1 7 (-35337628032461) true).map Grid.toRows)
def box27686_19_gram1052_right : Option (Grid 12) := box27686_19_gram1052_rightRows.map Grid.ofRows
theorem box27686_19_gram1052_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1052_run0 0 0 1 7 (-35337628032461) true = box27686_19_gram1052_right := by decide +kernel

theorem box27686_19_gram1077_run : box27686_19_gram655_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram655_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram655_right

def box27686_19_gram1077_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram655_right 0 0 3 7 (64748768660007) false).map Grid.toRows)
def box27686_19_gram1077_left : Option (Grid 12) := box27686_19_gram1077_leftRows.map Grid.ofRows
theorem box27686_19_gram1077_left_eq : splitChild? row27686Orientation.signs box27686_19_gram655_right 0 0 3 7 (64748768660007) false = box27686_19_gram1077_left := by decide +kernel

def box27686_19_gram1077_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram655_right 0 0 3 7 (64748768660007) true).map Grid.toRows)
def box27686_19_gram1077_right : Option (Grid 12) := box27686_19_gram1077_rightRows.map Grid.ofRows
theorem box27686_19_gram1077_right_eq : splitChild? row27686Orientation.signs box27686_19_gram655_right 0 0 3 7 (64748768660007) true = box27686_19_gram1077_right := by decide +kernel

theorem box27686_19_gram1078_run : box27686_19_gram1077_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1077_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1077_left

def box27686_19_gram1078_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1077_left 0 0 1 7 (-69766550867537) false).map Grid.toRows)
def box27686_19_gram1078_left : Option (Grid 12) := box27686_19_gram1078_leftRows.map Grid.ofRows
theorem box27686_19_gram1078_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1077_left 0 0 1 7 (-69766550867537) false = box27686_19_gram1078_left := by decide +kernel

def box27686_19_gram1078_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1077_left 0 0 1 7 (-69766550867537) true).map Grid.toRows)
def box27686_19_gram1078_right : Option (Grid 12) := box27686_19_gram1078_rightRows.map Grid.ofRows
theorem box27686_19_gram1078_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1077_left 0 0 1 7 (-69766550867537) true = box27686_19_gram1078_right := by decide +kernel

theorem box27686_19_gram1079_run : box27686_19_gram1078_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1078_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1078_left

def box27686_19_gram1079_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1078_left 0 0 1 10 (161577011761072) false).map Grid.toRows)
def box27686_19_gram1079_left : Option (Grid 12) := box27686_19_gram1079_leftRows.map Grid.ofRows
theorem box27686_19_gram1079_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1078_left 0 0 1 10 (161577011761072) false = box27686_19_gram1079_left := by decide +kernel

def box27686_19_gram1079_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1078_left 0 0 1 10 (161577011761072) true).map Grid.toRows)
def box27686_19_gram1079_right : Option (Grid 12) := box27686_19_gram1079_rightRows.map Grid.ofRows
theorem box27686_19_gram1079_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1078_left 0 0 1 10 (161577011761072) true = box27686_19_gram1079_right := by decide +kernel

def box27686_19_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1079_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_19_gram1080_run0 : Option (Grid 12) := box27686_19_gram1080_run0Rows.map Grid.ofRows
theorem box27686_19_gram1080_run0_eq : (box27686_19_gram1079_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_19_gram1080_run0 := by decide +kernel

theorem box27686_19_gram1080_run : box27686_19_gram1079_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_19_gram1080_run0 :=
  box27686_19_gram1080_run0_eq

def box27686_19_gram1080_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1080_run0 0 0 3 7 (40959856402035) false).map Grid.toRows)
def box27686_19_gram1080_left : Option (Grid 12) := box27686_19_gram1080_leftRows.map Grid.ofRows
theorem box27686_19_gram1080_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1080_run0 0 0 3 7 (40959856402035) false = box27686_19_gram1080_left := by decide +kernel

def box27686_19_gram1080_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1080_run0 0 0 3 7 (40959856402035) true).map Grid.toRows)
def box27686_19_gram1080_right : Option (Grid 12) := box27686_19_gram1080_rightRows.map Grid.ofRows
theorem box27686_19_gram1080_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1080_run0 0 0 3 7 (40959856402035) true = box27686_19_gram1080_right := by decide +kernel

theorem box27686_19_gram1081_run : box27686_19_gram1080_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1080_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1080_left

def box27686_19_gram1081_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1080_left 0 0 1 7 (-92719166090921) false).map Grid.toRows)
def box27686_19_gram1081_left : Option (Grid 12) := box27686_19_gram1081_leftRows.map Grid.ofRows
theorem box27686_19_gram1081_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1080_left 0 0 1 7 (-92719166090921) false = box27686_19_gram1081_left := by decide +kernel

def box27686_19_gram1081_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1080_left 0 0 1 7 (-92719166090921) true).map Grid.toRows)
def box27686_19_gram1081_right : Option (Grid 12) := box27686_19_gram1081_rightRows.map Grid.ofRows
theorem box27686_19_gram1081_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1080_left 0 0 1 7 (-92719166090921) true = box27686_19_gram1081_right := by decide +kernel

def box27686_19_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1081_right.bind (run row27686Orientation.signs 6 0x92309541437575a1a4715471))).map Grid.toRows)
def box27686_19_gram1111_run0 : Option (Grid 12) := box27686_19_gram1111_run0Rows.map Grid.ofRows
theorem box27686_19_gram1111_run0_eq : (box27686_19_gram1081_right.bind (run row27686Orientation.signs 6 0x92309541437575a1a4715471)) = box27686_19_gram1111_run0 := by decide +kernel

theorem box27686_19_gram1111_run : box27686_19_gram1081_right.bind (run row27686Orientation.signs 6 0x92309541437575a1a4715471) = box27686_19_gram1111_run0 :=
  box27686_19_gram1111_run0_eq

def box27686_19_gram1111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1111_run0 0 0 1 10 (138624396537688) false).map Grid.toRows)
def box27686_19_gram1111_left : Option (Grid 12) := box27686_19_gram1111_leftRows.map Grid.ofRows
theorem box27686_19_gram1111_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1111_run0 0 0 1 10 (138624396537688) false = box27686_19_gram1111_left := by decide +kernel

def box27686_19_gram1111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1111_run0 0 0 1 10 (138624396537688) true).map Grid.toRows)
def box27686_19_gram1111_right : Option (Grid 12) := box27686_19_gram1111_rightRows.map Grid.ofRows
theorem box27686_19_gram1111_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1111_run0 0 0 1 10 (138624396537688) true = box27686_19_gram1111_right := by decide +kernel

def box27686_19_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1111_right.bind (run row27686Orientation.signs 3 0x75a1a471a341))).map Grid.toRows)
def box27686_19_gram1127_run0 : Option (Grid 12) := box27686_19_gram1127_run0Rows.map Grid.ofRows
theorem box27686_19_gram1127_run0_eq : (box27686_19_gram1111_right.bind (run row27686Orientation.signs 3 0x75a1a471a341)) = box27686_19_gram1127_run0 := by decide +kernel

theorem box27686_19_gram1127_run : box27686_19_gram1111_right.bind (run row27686Orientation.signs 3 0x75a1a471a341) = box27686_19_gram1127_run0 :=
  box27686_19_gram1127_run0_eq

def box27686_19_gram1127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1127_run0 0 0 3 7 (29065400273049) false).map Grid.toRows)
def box27686_19_gram1127_left : Option (Grid 12) := box27686_19_gram1127_leftRows.map Grid.ofRows
theorem box27686_19_gram1127_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1127_run0 0 0 3 7 (29065400273049) false = box27686_19_gram1127_left := by decide +kernel

def box27686_19_gram1127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1127_run0 0 0 3 7 (29065400273049) true).map Grid.toRows)
def box27686_19_gram1127_right : Option (Grid 12) := box27686_19_gram1127_rightRows.map Grid.ofRows
theorem box27686_19_gram1127_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1127_run0 0 0 3 7 (29065400273049) true = box27686_19_gram1127_right := by decide +kernel

theorem box27686_19_gram1154_run : box27686_19_gram1080_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1080_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1080_right

def box27686_19_gram1154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1080_right 0 0 1 7 (-92719166090921) false).map Grid.toRows)
def box27686_19_gram1154_left : Option (Grid 12) := box27686_19_gram1154_leftRows.map Grid.ofRows
theorem box27686_19_gram1154_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1080_right 0 0 1 7 (-92719166090921) false = box27686_19_gram1154_left := by decide +kernel

def box27686_19_gram1154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1080_right 0 0 1 7 (-92719166090921) true).map Grid.toRows)
def box27686_19_gram1154_right : Option (Grid 12) := box27686_19_gram1154_rightRows.map Grid.ofRows
theorem box27686_19_gram1154_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1080_right 0 0 1 7 (-92719166090921) true = box27686_19_gram1154_right := by decide +kernel

def box27686_19_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1154_right.bind (run row27686Orientation.signs 6 0x954143a7a4715471a3717031))).map Grid.toRows)
def box27686_19_gram1174_run0 : Option (Grid 12) := box27686_19_gram1174_run0Rows.map Grid.ofRows
theorem box27686_19_gram1174_run0_eq : (box27686_19_gram1154_right.bind (run row27686Orientation.signs 6 0x954143a7a4715471a3717031)) = box27686_19_gram1174_run0 := by decide +kernel

theorem box27686_19_gram1174_run : box27686_19_gram1154_right.bind (run row27686Orientation.signs 6 0x954143a7a4715471a3717031) = box27686_19_gram1174_run0 :=
  box27686_19_gram1174_run0_eq

def box27686_19_gram1174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1174_run0 0 0 1 10 (138624396537688) false).map Grid.toRows)
def box27686_19_gram1174_left : Option (Grid 12) := box27686_19_gram1174_leftRows.map Grid.ofRows
theorem box27686_19_gram1174_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1174_run0 0 0 1 10 (138624396537688) false = box27686_19_gram1174_left := by decide +kernel

def box27686_19_gram1174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1174_run0 0 0 1 10 (138624396537688) true).map Grid.toRows)
def box27686_19_gram1174_right : Option (Grid 12) := box27686_19_gram1174_rightRows.map Grid.ofRows
theorem box27686_19_gram1174_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1174_run0 0 0 1 10 (138624396537688) true = box27686_19_gram1174_right := by decide +kernel

theorem box27686_19_gram1213_run : box27686_19_gram1079_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1079_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1079_right

def box27686_19_gram1213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1079_right 0 0 3 7 (40959856402035) false).map Grid.toRows)
def box27686_19_gram1213_left : Option (Grid 12) := box27686_19_gram1213_leftRows.map Grid.ofRows
theorem box27686_19_gram1213_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1079_right 0 0 3 7 (40959856402035) false = box27686_19_gram1213_left := by decide +kernel

def box27686_19_gram1213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1079_right 0 0 3 7 (40959856402035) true).map Grid.toRows)
def box27686_19_gram1213_right : Option (Grid 12) := box27686_19_gram1213_rightRows.map Grid.ofRows
theorem box27686_19_gram1213_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1079_right 0 0 3 7 (40959856402035) true = box27686_19_gram1213_right := by decide +kernel

def box27686_19_gram1214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1213_left.bind (run row27686Orientation.signs 1 0xa341))).map Grid.toRows)
def box27686_19_gram1214_run0 : Option (Grid 12) := box27686_19_gram1214_run0Rows.map Grid.ofRows
theorem box27686_19_gram1214_run0_eq : (box27686_19_gram1213_left.bind (run row27686Orientation.signs 1 0xa341)) = box27686_19_gram1214_run0 := by decide +kernel

theorem box27686_19_gram1214_run : box27686_19_gram1213_left.bind (run row27686Orientation.signs 1 0xa341) = box27686_19_gram1214_run0 :=
  box27686_19_gram1214_run0_eq

def box27686_19_gram1214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1214_run0 0 0 1 10 (184529626984456) false).map Grid.toRows)
def box27686_19_gram1214_left : Option (Grid 12) := box27686_19_gram1214_leftRows.map Grid.ofRows
theorem box27686_19_gram1214_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1214_run0 0 0 1 10 (184529626984456) false = box27686_19_gram1214_left := by decide +kernel

def box27686_19_gram1214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1214_run0 0 0 1 10 (184529626984456) true).map Grid.toRows)
def box27686_19_gram1214_right : Option (Grid 12) := box27686_19_gram1214_rightRows.map Grid.ofRows
theorem box27686_19_gram1214_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1214_run0 0 0 1 10 (184529626984456) true = box27686_19_gram1214_right := by decide +kernel

def box27686_19_gram1215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1214_left.bind (run row27686Orientation.signs 4 0x43a7a471a931a031))).map Grid.toRows)
def box27686_19_gram1215_run0 : Option (Grid 12) := box27686_19_gram1215_run0Rows.map Grid.ofRows
theorem box27686_19_gram1215_run0_eq : (box27686_19_gram1214_left.bind (run row27686Orientation.signs 4 0x43a7a471a931a031)) = box27686_19_gram1215_run0 := by decide +kernel

theorem box27686_19_gram1215_run : box27686_19_gram1214_left.bind (run row27686Orientation.signs 4 0x43a7a471a931a031) = box27686_19_gram1215_run0 :=
  box27686_19_gram1215_run0_eq

def box27686_19_gram1215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1215_run0 0 0 1 7 (-92719166090921) false).map Grid.toRows)
def box27686_19_gram1215_left : Option (Grid 12) := box27686_19_gram1215_leftRows.map Grid.ofRows
theorem box27686_19_gram1215_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1215_run0 0 0 1 7 (-92719166090921) false = box27686_19_gram1215_left := by decide +kernel

def box27686_19_gram1215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1215_run0 0 0 1 7 (-92719166090921) true).map Grid.toRows)
def box27686_19_gram1215_right : Option (Grid 12) := box27686_19_gram1215_rightRows.map Grid.ofRows
theorem box27686_19_gram1215_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1215_run0 0 0 1 7 (-92719166090921) true = box27686_19_gram1215_right := by decide +kernel

theorem box27686_19_gram1258_run : box27686_19_gram1078_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1078_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1078_right

def box27686_19_gram1258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1078_right 0 0 1 10 (160939177228575) false).map Grid.toRows)
def box27686_19_gram1258_left : Option (Grid 12) := box27686_19_gram1258_leftRows.map Grid.ofRows
theorem box27686_19_gram1258_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1078_right 0 0 1 10 (160939177228575) false = box27686_19_gram1258_left := by decide +kernel

def box27686_19_gram1258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1078_right 0 0 1 10 (160939177228575) true).map Grid.toRows)
def box27686_19_gram1258_right : Option (Grid 12) := box27686_19_gram1258_rightRows.map Grid.ofRows
theorem box27686_19_gram1258_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1078_right 0 0 1 10 (160939177228575) true = box27686_19_gram1258_right := by decide +kernel

theorem box27686_19_gram1259_run : box27686_19_gram1258_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1258_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1258_left

def box27686_19_gram1259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1258_left 0 0 3 7 (40959856402035) false).map Grid.toRows)
def box27686_19_gram1259_left : Option (Grid 12) := box27686_19_gram1259_leftRows.map Grid.ofRows
theorem box27686_19_gram1259_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1258_left 0 0 3 7 (40959856402035) false = box27686_19_gram1259_left := by decide +kernel

def box27686_19_gram1259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1258_left 0 0 3 7 (40959856402035) true).map Grid.toRows)
def box27686_19_gram1259_right : Option (Grid 12) := box27686_19_gram1259_rightRows.map Grid.ofRows
theorem box27686_19_gram1259_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1258_left 0 0 3 7 (40959856402035) true = box27686_19_gram1259_right := by decide +kernel

def box27686_19_gram1260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1259_left.bind (run row27686Orientation.signs 13 0x2173213032102173321021732130321021732130327070327031))).map Grid.toRows)
def box27686_19_gram1260_run0 : Option (Grid 12) := box27686_19_gram1260_run0Rows.map Grid.ofRows
theorem box27686_19_gram1260_run0_eq : (box27686_19_gram1259_left.bind (run row27686Orientation.signs 13 0x2173213032102173321021732130321021732130327070327031)) = box27686_19_gram1260_run0 := by decide +kernel

theorem box27686_19_gram1260_run : box27686_19_gram1259_left.bind (run row27686Orientation.signs 13 0x2173213032102173321021732130321021732130327070327031) = box27686_19_gram1260_run0 :=
  box27686_19_gram1260_run0_eq

def box27686_19_gram1260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1260_run0 0 0 1 7 (-46813935644153) false).map Grid.toRows)
def box27686_19_gram1260_left : Option (Grid 12) := box27686_19_gram1260_leftRows.map Grid.ofRows
theorem box27686_19_gram1260_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1260_run0 0 0 1 7 (-46813935644153) false = box27686_19_gram1260_left := by decide +kernel

def box27686_19_gram1260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1260_run0 0 0 1 7 (-46813935644153) true).map Grid.toRows)
def box27686_19_gram1260_right : Option (Grid 12) := box27686_19_gram1260_rightRows.map Grid.ofRows
theorem box27686_19_gram1260_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1260_run0 0 0 1 7 (-46813935644153) true = box27686_19_gram1260_right := by decide +kernel

def box27686_19_gram1261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1260_left.bind (run row27686Orientation.signs 2 0x9230a371))).map Grid.toRows)
def box27686_19_gram1261_run0 : Option (Grid 12) := box27686_19_gram1261_run0Rows.map Grid.ofRows
theorem box27686_19_gram1261_run0_eq : (box27686_19_gram1260_left.bind (run row27686Orientation.signs 2 0x9230a371)) = box27686_19_gram1261_run0 := by decide +kernel

theorem box27686_19_gram1261_run : box27686_19_gram1260_left.bind (run row27686Orientation.signs 2 0x9230a371) = box27686_19_gram1261_run0 :=
  box27686_19_gram1261_run0_eq

def box27686_19_gram1261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1261_run0 0 0 1 10 (138305479271439) false).map Grid.toRows)
def box27686_19_gram1261_left : Option (Grid 12) := box27686_19_gram1261_leftRows.map Grid.ofRows
theorem box27686_19_gram1261_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1261_run0 0 0 1 10 (138305479271439) false = box27686_19_gram1261_left := by decide +kernel

def box27686_19_gram1261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1261_run0 0 0 1 10 (138305479271439) true).map Grid.toRows)
def box27686_19_gram1261_right : Option (Grid 12) := box27686_19_gram1261_rightRows.map Grid.ofRows
theorem box27686_19_gram1261_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1261_run0 0 0 1 10 (138305479271439) true = box27686_19_gram1261_right := by decide +kernel

def box27686_19_gram1281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1261_right.bind (run row27686Orientation.signs 3 0x75a1a471a931))).map Grid.toRows)
def box27686_19_gram1281_run0 : Option (Grid 12) := box27686_19_gram1281_run0Rows.map Grid.ofRows
theorem box27686_19_gram1281_run0_eq : (box27686_19_gram1261_right.bind (run row27686Orientation.signs 3 0x75a1a471a931)) = box27686_19_gram1281_run0 := by decide +kernel

theorem box27686_19_gram1281_run : box27686_19_gram1261_right.bind (run row27686Orientation.signs 3 0x75a1a471a931) = box27686_19_gram1281_run0 :=
  box27686_19_gram1281_run0_eq

def box27686_19_gram1281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1281_run0 0 0 3 7 (29065400273049) false).map Grid.toRows)
def box27686_19_gram1281_left : Option (Grid 12) := box27686_19_gram1281_leftRows.map Grid.ofRows
theorem box27686_19_gram1281_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1281_run0 0 0 3 7 (29065400273049) false = box27686_19_gram1281_left := by decide +kernel

def box27686_19_gram1281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1281_run0 0 0 3 7 (29065400273049) true).map Grid.toRows)
def box27686_19_gram1281_right : Option (Grid 12) := box27686_19_gram1281_rightRows.map Grid.ofRows
theorem box27686_19_gram1281_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1281_run0 0 0 3 7 (29065400273049) true = box27686_19_gram1281_right := by decide +kernel

def box27686_19_gram1302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1260_right.bind (run row27686Orientation.signs 32 0x2130321021732130321061a52173a6537653635253712130321075a352732173537192302130321075a3217363725371954121303210217375a15471a37121303210))).map Grid.toRows)
def box27686_19_gram1302_run0 : Option (Grid 12) := box27686_19_gram1302_run0Rows.map Grid.ofRows
theorem box27686_19_gram1302_run0_eq : (box27686_19_gram1260_right.bind (run row27686Orientation.signs 32 0x2130321021732130321061a52173a6537653635253712130321075a352732173537192302130321075a3217363725371954121303210217375a15471a37121303210)) = box27686_19_gram1302_run0 := by decide +kernel

def box27686_19_gram1302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1302_run0.bind (run row27686Orientation.signs 1 0x2130))).map Grid.toRows)
def box27686_19_gram1302_run32 : Option (Grid 12) := box27686_19_gram1302_run32Rows.map Grid.ofRows
theorem box27686_19_gram1302_run32_eq : (box27686_19_gram1302_run0.bind (run row27686Orientation.signs 1 0x2130)) = box27686_19_gram1302_run32 := by decide +kernel

theorem box27686_19_gram1302_run : box27686_19_gram1260_right.bind (run row27686Orientation.signs 33 0x2130321021732130321061a52173a6537653635253712130321075a352732173537192302130321075a3217363725371954121303210217375a15471a37121303210) = box27686_19_gram1302_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x2130321021732130321061a52173a6537653635253712130321075a352732173537192302130321075a3217363725371954121303210217375a15471a37121303210 box27686_19_gram1302_run0_eq (box27686_19_gram1302_run32_eq)

def box27686_19_gram1302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1302_run32 0 0 1 10 (138305479271439) false).map Grid.toRows)
def box27686_19_gram1302_left : Option (Grid 12) := box27686_19_gram1302_leftRows.map Grid.ofRows
theorem box27686_19_gram1302_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1302_run32 0 0 1 10 (138305479271439) false = box27686_19_gram1302_left := by decide +kernel

def box27686_19_gram1302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1302_run32 0 0 1 10 (138305479271439) true).map Grid.toRows)
def box27686_19_gram1302_right : Option (Grid 12) := box27686_19_gram1302_rightRows.map Grid.ofRows
theorem box27686_19_gram1302_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1302_run32 0 0 1 10 (138305479271439) true = box27686_19_gram1302_right := by decide +kernel

theorem box27686_19_gram1325_run : box27686_19_gram1259_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1259_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1259_right

def box27686_19_gram1325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1259_right 0 0 1 7 (-46813935644153) false).map Grid.toRows)
def box27686_19_gram1325_left : Option (Grid 12) := box27686_19_gram1325_leftRows.map Grid.ofRows
theorem box27686_19_gram1325_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1259_right 0 0 1 7 (-46813935644153) false = box27686_19_gram1325_left := by decide +kernel

def box27686_19_gram1325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1259_right 0 0 1 7 (-46813935644153) true).map Grid.toRows)
def box27686_19_gram1325_right : Option (Grid 12) := box27686_19_gram1325_rightRows.map Grid.ofRows
theorem box27686_19_gram1325_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1259_right 0 0 1 7 (-46813935644153) true = box27686_19_gram1325_right := by decide +kernel

def box27686_19_gram1326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1325_left.bind (run row27686Orientation.signs 2 0x92307031))).map Grid.toRows)
def box27686_19_gram1326_run0 : Option (Grid 12) := box27686_19_gram1326_run0Rows.map Grid.ofRows
theorem box27686_19_gram1326_run0_eq : (box27686_19_gram1325_left.bind (run row27686Orientation.signs 2 0x92307031)) = box27686_19_gram1326_run0 := by decide +kernel

theorem box27686_19_gram1326_run : box27686_19_gram1325_left.bind (run row27686Orientation.signs 2 0x92307031) = box27686_19_gram1326_run0 :=
  box27686_19_gram1326_run0_eq

def box27686_19_gram1326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1326_run0 0 0 1 10 (138305479271439) false).map Grid.toRows)
def box27686_19_gram1326_left : Option (Grid 12) := box27686_19_gram1326_leftRows.map Grid.ofRows
theorem box27686_19_gram1326_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1326_run0 0 0 1 10 (138305479271439) false = box27686_19_gram1326_left := by decide +kernel

def box27686_19_gram1326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1326_run0 0 0 1 10 (138305479271439) true).map Grid.toRows)
def box27686_19_gram1326_right : Option (Grid 12) := box27686_19_gram1326_rightRows.map Grid.ofRows
theorem box27686_19_gram1326_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1326_run0 0 0 1 10 (138305479271439) true = box27686_19_gram1326_right := by decide +kernel

def box27686_19_gram1344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1326_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_19_gram1344_run0 : Option (Grid 12) := box27686_19_gram1344_run0Rows.map Grid.ofRows
theorem box27686_19_gram1344_run0_eq : (box27686_19_gram1326_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_19_gram1344_run0 := by decide +kernel

theorem box27686_19_gram1344_run : box27686_19_gram1326_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_19_gram1344_run0 :=
  box27686_19_gram1344_run0_eq

def box27686_19_gram1344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1344_run0 0 0 3 7 (52854312531021) false).map Grid.toRows)
def box27686_19_gram1344_left : Option (Grid 12) := box27686_19_gram1344_leftRows.map Grid.ofRows
theorem box27686_19_gram1344_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1344_run0 0 0 3 7 (52854312531021) false = box27686_19_gram1344_left := by decide +kernel

def box27686_19_gram1344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1344_run0 0 0 3 7 (52854312531021) true).map Grid.toRows)
def box27686_19_gram1344_right : Option (Grid 12) := box27686_19_gram1344_rightRows.map Grid.ofRows
theorem box27686_19_gram1344_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1344_run0 0 0 3 7 (52854312531021) true = box27686_19_gram1344_right := by decide +kernel

def box27686_19_gram1369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1325_right.bind (run row27686Orientation.signs 3 0x327092307031))).map Grid.toRows)
def box27686_19_gram1369_run0 : Option (Grid 12) := box27686_19_gram1369_run0Rows.map Grid.ofRows
theorem box27686_19_gram1369_run0_eq : (box27686_19_gram1325_right.bind (run row27686Orientation.signs 3 0x327092307031)) = box27686_19_gram1369_run0 := by decide +kernel

theorem box27686_19_gram1369_run : box27686_19_gram1325_right.bind (run row27686Orientation.signs 3 0x327092307031) = box27686_19_gram1369_run0 :=
  box27686_19_gram1369_run0_eq

def box27686_19_gram1369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1369_run0 0 0 1 10 (138305479271439) false).map Grid.toRows)
def box27686_19_gram1369_left : Option (Grid 12) := box27686_19_gram1369_leftRows.map Grid.ofRows
theorem box27686_19_gram1369_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1369_run0 0 0 1 10 (138305479271439) false = box27686_19_gram1369_left := by decide +kernel

def box27686_19_gram1369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1369_run0 0 0 1 10 (138305479271439) true).map Grid.toRows)
def box27686_19_gram1369_right : Option (Grid 12) := box27686_19_gram1369_rightRows.map Grid.ofRows
theorem box27686_19_gram1369_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1369_run0 0 0 1 10 (138305479271439) true = box27686_19_gram1369_right := by decide +kernel

theorem box27686_19_gram1423_run : box27686_19_gram1077_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1077_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1077_right

def box27686_19_gram1423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1077_right 0 0 1 7 (-69766550867537) false).map Grid.toRows)
def box27686_19_gram1423_left : Option (Grid 12) := box27686_19_gram1423_leftRows.map Grid.ofRows
theorem box27686_19_gram1423_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1077_right 0 0 1 7 (-69766550867537) false = box27686_19_gram1423_left := by decide +kernel

def box27686_19_gram1423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1077_right 0 0 1 7 (-69766550867537) true).map Grid.toRows)
def box27686_19_gram1423_right : Option (Grid 12) := box27686_19_gram1423_rightRows.map Grid.ofRows
theorem box27686_19_gram1423_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1077_right 0 0 1 7 (-69766550867537) true = box27686_19_gram1423_right := by decide +kernel

theorem box27686_19_gram1424_run : box27686_19_gram1423_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1423_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1423_left

def box27686_19_gram1424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1423_left 0 0 1 10 (161577011761072) false).map Grid.toRows)
def box27686_19_gram1424_left : Option (Grid 12) := box27686_19_gram1424_leftRows.map Grid.ofRows
theorem box27686_19_gram1424_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1423_left 0 0 1 10 (161577011761072) false = box27686_19_gram1424_left := by decide +kernel

def box27686_19_gram1424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1423_left 0 0 1 10 (161577011761072) true).map Grid.toRows)
def box27686_19_gram1424_right : Option (Grid 12) := box27686_19_gram1424_rightRows.map Grid.ofRows
theorem box27686_19_gram1424_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1423_left 0 0 1 10 (161577011761072) true = box27686_19_gram1424_right := by decide +kernel

theorem box27686_19_gram1425_run : box27686_19_gram1424_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1424_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1424_left

def box27686_19_gram1425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1424_left 0 0 3 7 (88537680917979) false).map Grid.toRows)
def box27686_19_gram1425_left : Option (Grid 12) := box27686_19_gram1425_leftRows.map Grid.ofRows
theorem box27686_19_gram1425_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1424_left 0 0 3 7 (88537680917979) false = box27686_19_gram1425_left := by decide +kernel

def box27686_19_gram1425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1424_left 0 0 3 7 (88537680917979) true).map Grid.toRows)
def box27686_19_gram1425_right : Option (Grid 12) := box27686_19_gram1425_rightRows.map Grid.ofRows
theorem box27686_19_gram1425_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1424_left 0 0 3 7 (88537680917979) true = box27686_19_gram1425_right := by decide +kernel

theorem box27686_19_gram1426_run : box27686_19_gram1425_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1425_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1425_left

def box27686_19_gram1426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1425_left 0 0 1 7 (-92719166090921) false).map Grid.toRows)
def box27686_19_gram1426_left : Option (Grid 12) := box27686_19_gram1426_leftRows.map Grid.ofRows
theorem box27686_19_gram1426_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1425_left 0 0 1 7 (-92719166090921) false = box27686_19_gram1426_left := by decide +kernel

def box27686_19_gram1426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1425_left 0 0 1 7 (-92719166090921) true).map Grid.toRows)
def box27686_19_gram1426_right : Option (Grid 12) := box27686_19_gram1426_rightRows.map Grid.ofRows
theorem box27686_19_gram1426_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1425_left 0 0 1 7 (-92719166090921) true = box27686_19_gram1426_right := by decide +kernel

def box27686_19_gram1432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1426_right.bind (run row27686Orientation.signs 6 0x95415431a974437197317031))).map Grid.toRows)
def box27686_19_gram1432_run0 : Option (Grid 12) := box27686_19_gram1432_run0Rows.map Grid.ofRows
theorem box27686_19_gram1432_run0_eq : (box27686_19_gram1426_right.bind (run row27686Orientation.signs 6 0x95415431a974437197317031)) = box27686_19_gram1432_run0 := by decide +kernel

theorem box27686_19_gram1432_run : box27686_19_gram1426_right.bind (run row27686Orientation.signs 6 0x95415431a974437197317031) = box27686_19_gram1432_run0 :=
  box27686_19_gram1432_run0_eq

def box27686_19_gram1432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1432_run0 0 0 1 10 (138624396537688) false).map Grid.toRows)
def box27686_19_gram1432_left : Option (Grid 12) := box27686_19_gram1432_leftRows.map Grid.ofRows
theorem box27686_19_gram1432_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1432_run0 0 0 1 10 (138624396537688) false = box27686_19_gram1432_left := by decide +kernel

def box27686_19_gram1432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1432_run0 0 0 1 10 (138624396537688) true).map Grid.toRows)
def box27686_19_gram1432_right : Option (Grid 12) := box27686_19_gram1432_rightRows.map Grid.ofRows
theorem box27686_19_gram1432_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1432_run0 0 0 1 10 (138624396537688) true = box27686_19_gram1432_right := by decide +kernel

theorem box27686_19_gram1487_run : box27686_19_gram1423_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1423_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1423_right

def box27686_19_gram1487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1423_right 0 0 1 10 (161577011761072) false).map Grid.toRows)
def box27686_19_gram1487_left : Option (Grid 12) := box27686_19_gram1487_leftRows.map Grid.ofRows
theorem box27686_19_gram1487_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1423_right 0 0 1 10 (161577011761072) false = box27686_19_gram1487_left := by decide +kernel

def box27686_19_gram1487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1423_right 0 0 1 10 (161577011761072) true).map Grid.toRows)
def box27686_19_gram1487_right : Option (Grid 12) := box27686_19_gram1487_rightRows.map Grid.ofRows
theorem box27686_19_gram1487_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1423_right 0 0 1 10 (161577011761072) true = box27686_19_gram1487_right := by decide +kernel

theorem box27686_19_gram1488_run : box27686_19_gram1487_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1487_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1487_left

def box27686_19_gram1488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1487_left 0 0 3 7 (88537680917979) false).map Grid.toRows)
def box27686_19_gram1488_left : Option (Grid 12) := box27686_19_gram1488_leftRows.map Grid.ofRows
theorem box27686_19_gram1488_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1487_left 0 0 3 7 (88537680917979) false = box27686_19_gram1488_left := by decide +kernel

def box27686_19_gram1488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1487_left 0 0 3 7 (88537680917979) true).map Grid.toRows)
def box27686_19_gram1488_right : Option (Grid 12) := box27686_19_gram1488_rightRows.map Grid.ofRows
theorem box27686_19_gram1488_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1487_left 0 0 3 7 (88537680917979) true = box27686_19_gram1488_right := by decide +kernel

theorem box27686_19_gram1489_run : box27686_19_gram1488_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1488_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1488_left

def box27686_19_gram1489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1488_left 0 0 1 7 (-46813935644153) false).map Grid.toRows)
def box27686_19_gram1489_left : Option (Grid 12) := box27686_19_gram1489_leftRows.map Grid.ofRows
theorem box27686_19_gram1489_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1488_left 0 0 1 7 (-46813935644153) false = box27686_19_gram1489_left := by decide +kernel

def box27686_19_gram1489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1488_left 0 0 1 7 (-46813935644153) true).map Grid.toRows)
def box27686_19_gram1489_right : Option (Grid 12) := box27686_19_gram1489_rightRows.map Grid.ofRows
theorem box27686_19_gram1489_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1488_left 0 0 1 7 (-46813935644153) true = box27686_19_gram1489_right := by decide +kernel

theorem box27686_19_gram1490_run : box27686_19_gram1489_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1489_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1489_left

def box27686_19_gram1490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1489_left 0 0 1 10 (138624396537688) false).map Grid.toRows)
def box27686_19_gram1490_left : Option (Grid 12) := box27686_19_gram1490_leftRows.map Grid.ofRows
theorem box27686_19_gram1490_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1489_left 0 0 1 10 (138624396537688) false = box27686_19_gram1490_left := by decide +kernel

def box27686_19_gram1490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1489_left 0 0 1 10 (138624396537688) true).map Grid.toRows)
def box27686_19_gram1490_right : Option (Grid 12) := box27686_19_gram1490_rightRows.map Grid.ofRows
theorem box27686_19_gram1490_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1489_left 0 0 1 10 (138624396537688) true = box27686_19_gram1490_right := by decide +kernel

def box27686_19_gram1491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1490_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
def box27686_19_gram1491_run0 : Option (Grid 12) := box27686_19_gram1491_run0Rows.map Grid.ofRows
theorem box27686_19_gram1491_run0_eq : (box27686_19_gram1490_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_19_gram1491_run0 := by decide +kernel

theorem box27686_19_gram1491_run : box27686_19_gram1490_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_19_gram1491_run0 :=
  box27686_19_gram1491_run0_eq

def box27686_19_gram1491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1491_run0 0 0 3 7 (76643224788993) false).map Grid.toRows)
def box27686_19_gram1491_left : Option (Grid 12) := box27686_19_gram1491_leftRows.map Grid.ofRows
theorem box27686_19_gram1491_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1491_run0 0 0 3 7 (76643224788993) false = box27686_19_gram1491_left := by decide +kernel

def box27686_19_gram1491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1491_run0 0 0 3 7 (76643224788993) true).map Grid.toRows)
def box27686_19_gram1491_right : Option (Grid 12) := box27686_19_gram1491_rightRows.map Grid.ofRows
theorem box27686_19_gram1491_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1491_run0 0 0 3 7 (76643224788993) true = box27686_19_gram1491_right := by decide +kernel

def box27686_19_gram1543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1489_right.bind (run row27686Orientation.signs 2 0xa0727031))).map Grid.toRows)
def box27686_19_gram1543_run0 : Option (Grid 12) := box27686_19_gram1543_run0Rows.map Grid.ofRows
theorem box27686_19_gram1543_run0_eq : (box27686_19_gram1489_right.bind (run row27686Orientation.signs 2 0xa0727031)) = box27686_19_gram1543_run0 := by decide +kernel

theorem box27686_19_gram1543_run : box27686_19_gram1489_right.bind (run row27686Orientation.signs 2 0xa0727031) = box27686_19_gram1543_run0 :=
  box27686_19_gram1543_run0_eq

def box27686_19_gram1543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1543_run0 0 0 1 10 (138624396537688) false).map Grid.toRows)
def box27686_19_gram1543_left : Option (Grid 12) := box27686_19_gram1543_leftRows.map Grid.ofRows
theorem box27686_19_gram1543_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1543_run0 0 0 1 10 (138624396537688) false = box27686_19_gram1543_left := by decide +kernel

def box27686_19_gram1543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1543_run0 0 0 1 10 (138624396537688) true).map Grid.toRows)
def box27686_19_gram1543_right : Option (Grid 12) := box27686_19_gram1543_rightRows.map Grid.ofRows
theorem box27686_19_gram1543_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1543_run0 0 0 1 10 (138624396537688) true = box27686_19_gram1543_right := by decide +kernel

def box27686_19_gram1544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1543_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_19_gram1544_run0 : Option (Grid 12) := box27686_19_gram1544_run0Rows.map Grid.ofRows
theorem box27686_19_gram1544_run0_eq : (box27686_19_gram1543_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_19_gram1544_run0 := by decide +kernel

theorem box27686_19_gram1544_run : box27686_19_gram1543_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_19_gram1544_run0 :=
  box27686_19_gram1544_run0_eq

def box27686_19_gram1544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1544_run0 0 0 3 7 (76643224788993) false).map Grid.toRows)
def box27686_19_gram1544_left : Option (Grid 12) := box27686_19_gram1544_leftRows.map Grid.ofRows
theorem box27686_19_gram1544_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1544_run0 0 0 3 7 (76643224788993) false = box27686_19_gram1544_left := by decide +kernel

def box27686_19_gram1544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1544_run0 0 0 3 7 (76643224788993) true).map Grid.toRows)
def box27686_19_gram1544_right : Option (Grid 12) := box27686_19_gram1544_rightRows.map Grid.ofRows
theorem box27686_19_gram1544_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1544_run0 0 0 3 7 (76643224788993) true = box27686_19_gram1544_right := by decide +kernel

theorem box27686_19_gram1572_run : box27686_19_gram1488_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1488_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1488_right

def box27686_19_gram1572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1488_right 0 0 1 7 (-46813935644153) false).map Grid.toRows)
def box27686_19_gram1572_left : Option (Grid 12) := box27686_19_gram1572_leftRows.map Grid.ofRows
theorem box27686_19_gram1572_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1488_right 0 0 1 7 (-46813935644153) false = box27686_19_gram1572_left := by decide +kernel

def box27686_19_gram1572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1488_right 0 0 1 7 (-46813935644153) true).map Grid.toRows)
def box27686_19_gram1572_right : Option (Grid 12) := box27686_19_gram1572_rightRows.map Grid.ofRows
theorem box27686_19_gram1572_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1488_right 0 0 1 7 (-46813935644153) true = box27686_19_gram1572_right := by decide +kernel

def box27686_19_gram1573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1572_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_19_gram1573_run0 : Option (Grid 12) := box27686_19_gram1573_run0Rows.map Grid.ofRows
theorem box27686_19_gram1573_run0_eq : (box27686_19_gram1572_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_19_gram1573_run0 := by decide +kernel

theorem box27686_19_gram1573_run : box27686_19_gram1572_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_19_gram1573_run0 :=
  box27686_19_gram1573_run0_eq

def box27686_19_gram1573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1573_run0 0 0 1 10 (138624396537688) false).map Grid.toRows)
def box27686_19_gram1573_left : Option (Grid 12) := box27686_19_gram1573_leftRows.map Grid.ofRows
theorem box27686_19_gram1573_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1573_run0 0 0 1 10 (138624396537688) false = box27686_19_gram1573_left := by decide +kernel

def box27686_19_gram1573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1573_run0 0 0 1 10 (138624396537688) true).map Grid.toRows)
def box27686_19_gram1573_right : Option (Grid 12) := box27686_19_gram1573_rightRows.map Grid.ofRows
theorem box27686_19_gram1573_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1573_run0 0 0 1 10 (138624396537688) true = box27686_19_gram1573_right := by decide +kernel

def box27686_19_gram1574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1573_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
def box27686_19_gram1574_run0 : Option (Grid 12) := box27686_19_gram1574_run0Rows.map Grid.ofRows
theorem box27686_19_gram1574_run0_eq : (box27686_19_gram1573_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_19_gram1574_run0 := by decide +kernel

theorem box27686_19_gram1574_run : box27686_19_gram1573_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_19_gram1574_run0 :=
  box27686_19_gram1574_run0_eq

def box27686_19_gram1574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1574_run0 0 0 3 7 (100432137046965) false).map Grid.toRows)
def box27686_19_gram1574_left : Option (Grid 12) := box27686_19_gram1574_leftRows.map Grid.ofRows
theorem box27686_19_gram1574_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1574_run0 0 0 3 7 (100432137046965) false = box27686_19_gram1574_left := by decide +kernel

def box27686_19_gram1574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1574_run0 0 0 3 7 (100432137046965) true).map Grid.toRows)
def box27686_19_gram1574_right : Option (Grid 12) := box27686_19_gram1574_rightRows.map Grid.ofRows
theorem box27686_19_gram1574_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1574_run0 0 0 3 7 (100432137046965) true = box27686_19_gram1574_right := by decide +kernel

theorem box27686_19_gram1640_run : box27686_19_gram584_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram584_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram584_right

def box27686_19_gram1640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram584_right 0 0 1 10 (115671781314304) false).map Grid.toRows)
def box27686_19_gram1640_left : Option (Grid 12) := box27686_19_gram1640_leftRows.map Grid.ofRows
theorem box27686_19_gram1640_left_eq : splitChild? row27686Orientation.signs box27686_19_gram584_right 0 0 1 10 (115671781314304) false = box27686_19_gram1640_left := by decide +kernel

def box27686_19_gram1640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram584_right 0 0 1 10 (115671781314304) true).map Grid.toRows)
def box27686_19_gram1640_right : Option (Grid 12) := box27686_19_gram1640_rightRows.map Grid.ofRows
theorem box27686_19_gram1640_right_eq : splitChild? row27686Orientation.signs box27686_19_gram584_right 0 0 1 10 (115671781314304) true = box27686_19_gram1640_right := by decide +kernel

theorem box27686_19_gram1641_run : box27686_19_gram1640_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1640_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1640_left

def box27686_19_gram1641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1640_left 0 0 1 7 (-83766217020414) false).map Grid.toRows)
def box27686_19_gram1641_left : Option (Grid 12) := box27686_19_gram1641_leftRows.map Grid.ofRows
theorem box27686_19_gram1641_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1640_left 0 0 1 7 (-83766217020414) false = box27686_19_gram1641_left := by decide +kernel

def box27686_19_gram1641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1640_left 0 0 1 7 (-83766217020414) true).map Grid.toRows)
def box27686_19_gram1641_right : Option (Grid 12) := box27686_19_gram1641_rightRows.map Grid.ofRows
theorem box27686_19_gram1641_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1640_left 0 0 1 7 (-83766217020414) true = box27686_19_gram1641_right := by decide +kernel

theorem box27686_19_gram1643_run : box27686_19_gram1641_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1641_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1641_right

def box27686_19_gram1643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1641_right 0 0 3 7 (159904417691896) false).map Grid.toRows)
def box27686_19_gram1643_left : Option (Grid 12) := box27686_19_gram1643_leftRows.map Grid.ofRows
theorem box27686_19_gram1643_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1641_right 0 0 3 7 (159904417691896) false = box27686_19_gram1643_left := by decide +kernel

def box27686_19_gram1643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1641_right 0 0 3 7 (159904417691896) true).map Grid.toRows)
def box27686_19_gram1643_right : Option (Grid 12) := box27686_19_gram1643_rightRows.map Grid.ofRows
theorem box27686_19_gram1643_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1641_right 0 0 3 7 (159904417691896) true = box27686_19_gram1643_right := by decide +kernel

theorem box27686_19_gram1644_run : box27686_19_gram1643_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1643_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1643_left

def box27686_19_gram1644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1643_left 0 0 1 10 (69766550867536) false).map Grid.toRows)
def box27686_19_gram1644_left : Option (Grid 12) := box27686_19_gram1644_leftRows.map Grid.ofRows
theorem box27686_19_gram1644_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1643_left 0 0 1 10 (69766550867536) false = box27686_19_gram1644_left := by decide +kernel

def box27686_19_gram1644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1643_left 0 0 1 10 (69766550867536) true).map Grid.toRows)
def box27686_19_gram1644_right : Option (Grid 12) := box27686_19_gram1644_rightRows.map Grid.ofRows
theorem box27686_19_gram1644_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1643_left 0 0 1 10 (69766550867536) true = box27686_19_gram1644_right := by decide +kernel

theorem box27686_19_gram1656_run : box27686_19_gram1644_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1644_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1644_right

def box27686_19_gram1656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1644_right 0 0 1 7 (-53813768720591) false).map Grid.toRows)
def box27686_19_gram1656_left : Option (Grid 12) := box27686_19_gram1656_leftRows.map Grid.ofRows
theorem box27686_19_gram1656_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1644_right 0 0 1 7 (-53813768720591) false = box27686_19_gram1656_left := by decide +kernel

def box27686_19_gram1656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1644_right 0 0 1 7 (-53813768720591) true).map Grid.toRows)
def box27686_19_gram1656_right : Option (Grid 12) := box27686_19_gram1656_rightRows.map Grid.ofRows
theorem box27686_19_gram1656_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1644_right 0 0 1 7 (-53813768720591) true = box27686_19_gram1656_right := by decide +kernel

theorem box27686_19_gram1664_run : box27686_19_gram1656_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1656_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1656_right

def box27686_19_gram1664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1656_right 0 0 3 7 (136115505433924) false).map Grid.toRows)
def box27686_19_gram1664_left : Option (Grid 12) := box27686_19_gram1664_leftRows.map Grid.ofRows
theorem box27686_19_gram1664_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1656_right 0 0 3 7 (136115505433924) false = box27686_19_gram1664_left := by decide +kernel

def box27686_19_gram1664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1656_right 0 0 3 7 (136115505433924) true).map Grid.toRows)
def box27686_19_gram1664_right : Option (Grid 12) := box27686_19_gram1664_rightRows.map Grid.ofRows
theorem box27686_19_gram1664_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1656_right 0 0 3 7 (136115505433924) true = box27686_19_gram1664_right := by decide +kernel

theorem box27686_19_gram1665_run : box27686_19_gram1664_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1664_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1664_left

def box27686_19_gram1665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1664_left 0 0 1 10 (92719166090920) false).map Grid.toRows)
def box27686_19_gram1665_left : Option (Grid 12) := box27686_19_gram1665_leftRows.map Grid.ofRows
theorem box27686_19_gram1665_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1664_left 0 0 1 10 (92719166090920) false = box27686_19_gram1665_left := by decide +kernel

def box27686_19_gram1665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1664_left 0 0 1 10 (92719166090920) true).map Grid.toRows)
def box27686_19_gram1665_right : Option (Grid 12) := box27686_19_gram1665_rightRows.map Grid.ofRows
theorem box27686_19_gram1665_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1664_left 0 0 1 10 (92719166090920) true = box27686_19_gram1665_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
