module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17503_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17503Pattern row17503Cuts (194217733930352, 194647598996347)))).map Grid.toRows)
def box17503_0_start : Option (Grid 11) := box17503_0_startRows.map Grid.ofRows
theorem box17503_0_start_eq : (some (angleStart row17503Pattern row17503Cuts (194217733930352, 194647598996347))) = box17503_0_start := by decide +kernel

def box17503_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_start.bind (run row17503Orientation.signs 8 0x403121306120321021303210213032102130321021303210))).map Grid.toRows)
def box17503_0_gram0_run0 : Option (Grid 11) := box17503_0_gram0_run0Rows.map Grid.ofRows
theorem box17503_0_gram0_run0_eq : (box17503_0_start.bind (run row17503Orientation.signs 8 0x403121306120321021303210213032102130321021303210)) = box17503_0_gram0_run0 := by decide +kernel

def box17503_0_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram0_run0.bind (run row17503Orientation.signs 4 0x4031213061203210))).map Grid.toRows)
def box17503_0_gram0_run8 : Option (Grid 11) := box17503_0_gram0_run8Rows.map Grid.ofRows
theorem box17503_0_gram0_run8_eq : (box17503_0_gram0_run0.bind (run row17503Orientation.signs 4 0x4031213061203210)) = box17503_0_gram0_run8 := by decide +kernel

theorem box17503_0_gram0_run : box17503_0_start.bind (run row17503Orientation.signs 12 0x403121306120321021303210213032102130321021303210) = box17503_0_gram0_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x403121306120321021303210213032102130321021303210 box17503_0_gram0_run0_eq (box17503_0_gram0_run8_eq)

def box17503_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram0_run8 0 0 1 10 (90596547554787) false).map Grid.toRows)
def box17503_0_gram0_left : Option (Grid 11) := box17503_0_gram0_leftRows.map Grid.ofRows
theorem box17503_0_gram0_left_eq : splitChild? row17503Orientation.signs box17503_0_gram0_run8 0 0 1 10 (90596547554787) false = box17503_0_gram0_left := by decide +kernel

def box17503_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram0_run8 0 0 1 10 (90596547554787) true).map Grid.toRows)
def box17503_0_gram0_right : Option (Grid 11) := box17503_0_gram0_rightRows.map Grid.ofRows
theorem box17503_0_gram0_right_eq : splitChild? row17503Orientation.signs box17503_0_gram0_run8 0 0 1 10 (90596547554787) true = box17503_0_gram0_right := by decide +kernel

theorem box17503_0_gram1_run : box17503_0_gram0_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram0_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram0_left

def box17503_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram0_left 0 0 8 10 (-90596547554788) false).map Grid.toRows)
def box17503_0_gram1_left : Option (Grid 11) := box17503_0_gram1_leftRows.map Grid.ofRows
theorem box17503_0_gram1_left_eq : splitChild? row17503Orientation.signs box17503_0_gram0_left 0 0 8 10 (-90596547554788) false = box17503_0_gram1_left := by decide +kernel

def box17503_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram0_left 0 0 8 10 (-90596547554788) true).map Grid.toRows)
def box17503_0_gram1_right : Option (Grid 11) := box17503_0_gram1_rightRows.map Grid.ofRows
theorem box17503_0_gram1_right_eq : splitChild? row17503Orientation.signs box17503_0_gram0_left 0 0 8 10 (-90596547554788) true = box17503_0_gram1_right := by decide +kernel

theorem box17503_0_gram2_run : box17503_0_gram1_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram1_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram1_left

def box17503_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram1_left 0 0 1 8 (94090350652408) false).map Grid.toRows)
def box17503_0_gram2_left : Option (Grid 11) := box17503_0_gram2_leftRows.map Grid.ofRows
theorem box17503_0_gram2_left_eq : splitChild? row17503Orientation.signs box17503_0_gram1_left 0 0 1 8 (94090350652408) false = box17503_0_gram2_left := by decide +kernel

def box17503_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram1_left 0 0 1 8 (94090350652408) true).map Grid.toRows)
def box17503_0_gram2_right : Option (Grid 11) := box17503_0_gram2_rightRows.map Grid.ofRows
theorem box17503_0_gram2_right_eq : splitChild? row17503Orientation.signs box17503_0_gram1_left 0 0 1 8 (94090350652408) true = box17503_0_gram2_right := by decide +kernel

theorem box17503_0_gram14_run : box17503_0_gram2_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram2_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram2_right

def box17503_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram2_right 0 0 1 10 (38571021834007) false).map Grid.toRows)
def box17503_0_gram14_left : Option (Grid 11) := box17503_0_gram14_leftRows.map Grid.ofRows
theorem box17503_0_gram14_left_eq : splitChild? row17503Orientation.signs box17503_0_gram2_right 0 0 1 10 (38571021834007) false = box17503_0_gram14_left := by decide +kernel

def box17503_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram2_right 0 0 1 10 (38571021834007) true).map Grid.toRows)
def box17503_0_gram14_right : Option (Grid 11) := box17503_0_gram14_rightRows.map Grid.ofRows
theorem box17503_0_gram14_right_eq : splitChild? row17503Orientation.signs box17503_0_gram2_right 0 0 1 10 (38571021834007) true = box17503_0_gram14_right := by decide +kernel

theorem box17503_0_gram58_run : box17503_0_gram14_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram14_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram14_right

def box17503_0_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram14_right 0 0 8 10 (-142622073275568) false).map Grid.toRows)
def box17503_0_gram58_left : Option (Grid 11) := box17503_0_gram58_leftRows.map Grid.ofRows
theorem box17503_0_gram58_left_eq : splitChild? row17503Orientation.signs box17503_0_gram14_right 0 0 8 10 (-142622073275568) false = box17503_0_gram58_left := by decide +kernel

def box17503_0_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram14_right 0 0 8 10 (-142622073275568) true).map Grid.toRows)
def box17503_0_gram58_right : Option (Grid 11) := box17503_0_gram58_rightRows.map Grid.ofRows
theorem box17503_0_gram58_right_eq : splitChild? row17503Orientation.signs box17503_0_gram14_right 0 0 8 10 (-142622073275568) true = box17503_0_gram58_right := by decide +kernel

def box17503_0_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram58_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5))).map Grid.toRows)
def box17503_0_gram59_run0 : Option (Grid 11) := box17503_0_gram59_run0Rows.map Grid.ofRows
theorem box17503_0_gram59_run0_eq : (box17503_0_gram58_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5)) = box17503_0_gram59_run0 := by decide +kernel

theorem box17503_0_gram59_run : box17503_0_gram58_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5) = box17503_0_gram59_run0 :=
  box17503_0_gram59_run0_eq

def box17503_0_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram59_run0 0 0 1 8 (144368974824377) false).map Grid.toRows)
def box17503_0_gram59_left : Option (Grid 11) := box17503_0_gram59_leftRows.map Grid.ofRows
theorem box17503_0_gram59_left_eq : splitChild? row17503Orientation.signs box17503_0_gram59_run0 0 0 1 8 (144368974824377) false = box17503_0_gram59_left := by decide +kernel

def box17503_0_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram59_run0 0 0 1 8 (144368974824377) true).map Grid.toRows)
def box17503_0_gram59_right : Option (Grid 11) := box17503_0_gram59_rightRows.map Grid.ofRows
theorem box17503_0_gram59_right_eq : splitChild? row17503Orientation.signs box17503_0_gram59_run0 0 0 1 8 (144368974824377) true = box17503_0_gram59_right := by decide +kernel

theorem box17503_0_gram126_run : box17503_0_gram58_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram58_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram58_right

def box17503_0_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram58_right 0 0 1 8 (144368974824377) false).map Grid.toRows)
def box17503_0_gram126_left : Option (Grid 11) := box17503_0_gram126_leftRows.map Grid.ofRows
theorem box17503_0_gram126_left_eq : splitChild? row17503Orientation.signs box17503_0_gram58_right 0 0 1 8 (144368974824377) false = box17503_0_gram126_left := by decide +kernel

def box17503_0_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram58_right 0 0 1 8 (144368974824377) true).map Grid.toRows)
def box17503_0_gram126_right : Option (Grid 11) := box17503_0_gram126_rightRows.map Grid.ofRows
theorem box17503_0_gram126_right_eq : splitChild? row17503Orientation.signs box17503_0_gram58_right 0 0 1 8 (144368974824377) true = box17503_0_gram126_right := by decide +kernel

def box17503_0_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram126_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_0_gram142_run0 : Option (Grid 11) := box17503_0_gram142_run0Rows.map Grid.ofRows
theorem box17503_0_gram142_run0_eq : (box17503_0_gram126_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_0_gram142_run0 := by decide +kernel

theorem box17503_0_gram142_run : box17503_0_gram126_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_0_gram142_run0 :=
  box17503_0_gram142_run0_eq

def box17503_0_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram142_run0 0 0 1 10 (64583784694397) false).map Grid.toRows)
def box17503_0_gram142_left : Option (Grid 11) := box17503_0_gram142_leftRows.map Grid.ofRows
theorem box17503_0_gram142_left_eq : splitChild? row17503Orientation.signs box17503_0_gram142_run0 0 0 1 10 (64583784694397) false = box17503_0_gram142_left := by decide +kernel

def box17503_0_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram142_run0 0 0 1 10 (64583784694397) true).map Grid.toRows)
def box17503_0_gram142_right : Option (Grid 11) := box17503_0_gram142_rightRows.map Grid.ofRows
theorem box17503_0_gram142_right_eq : splitChild? row17503Orientation.signs box17503_0_gram142_run0 0 0 1 10 (64583784694397) true = box17503_0_gram142_right := by decide +kernel

def box17503_0_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_0_gram246_run0 : Option (Grid 11) := box17503_0_gram246_run0Rows.map Grid.ofRows
theorem box17503_0_gram246_run0_eq : (box17503_0_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_0_gram246_run0 := by decide +kernel

theorem box17503_0_gram246_run : box17503_0_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_0_gram246_run0 :=
  box17503_0_gram246_run0_eq

def box17503_0_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram246_run0 0 0 8 10 (-90596547554788) false).map Grid.toRows)
def box17503_0_gram246_left : Option (Grid 11) := box17503_0_gram246_leftRows.map Grid.ofRows
theorem box17503_0_gram246_left_eq : splitChild? row17503Orientation.signs box17503_0_gram246_run0 0 0 8 10 (-90596547554788) false = box17503_0_gram246_left := by decide +kernel

def box17503_0_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram246_run0 0 0 8 10 (-90596547554788) true).map Grid.toRows)
def box17503_0_gram246_right : Option (Grid 11) := box17503_0_gram246_rightRows.map Grid.ofRows
theorem box17503_0_gram246_right_eq : splitChild? row17503Orientation.signs box17503_0_gram246_run0 0 0 8 10 (-90596547554788) true = box17503_0_gram246_right := by decide +kernel

def box17503_0_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram246_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
def box17503_0_gram247_run0 : Option (Grid 11) := box17503_0_gram247_run0Rows.map Grid.ofRows
theorem box17503_0_gram247_run0_eq : (box17503_0_gram246_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_0_gram247_run0 := by decide +kernel

theorem box17503_0_gram247_run : box17503_0_gram246_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_0_gram247_run0 :=
  box17503_0_gram247_run0_eq

def box17503_0_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram247_run0 0 0 1 8 (94090350652408) false).map Grid.toRows)
def box17503_0_gram247_left : Option (Grid 11) := box17503_0_gram247_leftRows.map Grid.ofRows
theorem box17503_0_gram247_left_eq : splitChild? row17503Orientation.signs box17503_0_gram247_run0 0 0 1 8 (94090350652408) false = box17503_0_gram247_left := by decide +kernel

def box17503_0_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram247_run0 0 0 1 8 (94090350652408) true).map Grid.toRows)
def box17503_0_gram247_right : Option (Grid 11) := box17503_0_gram247_rightRows.map Grid.ofRows
theorem box17503_0_gram247_right_eq : splitChild? row17503Orientation.signs box17503_0_gram247_run0 0 0 1 8 (94090350652408) true = box17503_0_gram247_right := by decide +kernel

def box17503_0_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram247_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
def box17503_0_gram248_run0 : Option (Grid 11) := box17503_0_gram248_run0Rows.map Grid.ofRows
theorem box17503_0_gram248_run0_eq : (box17503_0_gram247_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_0_gram248_run0 := by decide +kernel

theorem box17503_0_gram248_run : box17503_0_gram247_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_0_gram248_run0 :=
  box17503_0_gram248_run0_eq

def box17503_0_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram248_run0 0 0 1 10 (142622073275567) false).map Grid.toRows)
def box17503_0_gram248_left : Option (Grid 11) := box17503_0_gram248_leftRows.map Grid.ofRows
theorem box17503_0_gram248_left_eq : splitChild? row17503Orientation.signs box17503_0_gram248_run0 0 0 1 10 (142622073275567) false = box17503_0_gram248_left := by decide +kernel

def box17503_0_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram248_run0 0 0 1 10 (142622073275567) true).map Grid.toRows)
def box17503_0_gram248_right : Option (Grid 11) := box17503_0_gram248_rightRows.map Grid.ofRows
theorem box17503_0_gram248_right_eq : splitChild? row17503Orientation.signs box17503_0_gram248_run0 0 0 1 10 (142622073275567) true = box17503_0_gram248_right := by decide +kernel

def box17503_0_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram248_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_0_gram288_run0 : Option (Grid 11) := box17503_0_gram288_run0Rows.map Grid.ofRows
theorem box17503_0_gram288_run0_eq : (box17503_0_gram248_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_0_gram288_run0 := by decide +kernel

theorem box17503_0_gram288_run : box17503_0_gram248_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_0_gram288_run0 :=
  box17503_0_gram288_run0_eq

def box17503_0_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram288_run0 0 0 8 10 (-142622073275568) false).map Grid.toRows)
def box17503_0_gram288_left : Option (Grid 11) := box17503_0_gram288_leftRows.map Grid.ofRows
theorem box17503_0_gram288_left_eq : splitChild? row17503Orientation.signs box17503_0_gram288_run0 0 0 8 10 (-142622073275568) false = box17503_0_gram288_left := by decide +kernel

def box17503_0_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram288_run0 0 0 8 10 (-142622073275568) true).map Grid.toRows)
def box17503_0_gram288_right : Option (Grid 11) := box17503_0_gram288_rightRows.map Grid.ofRows
theorem box17503_0_gram288_right_eq : splitChild? row17503Orientation.signs box17503_0_gram288_run0 0 0 8 10 (-142622073275568) true = box17503_0_gram288_right := by decide +kernel

theorem box17503_0_gram335_run : box17503_0_gram247_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram247_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram247_right

def box17503_0_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram247_right 0 0 1 10 (142622073275567) false).map Grid.toRows)
def box17503_0_gram335_left : Option (Grid 11) := box17503_0_gram335_leftRows.map Grid.ofRows
theorem box17503_0_gram335_left_eq : splitChild? row17503Orientation.signs box17503_0_gram247_right 0 0 1 10 (142622073275567) false = box17503_0_gram335_left := by decide +kernel

def box17503_0_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram247_right 0 0 1 10 (142622073275567) true).map Grid.toRows)
def box17503_0_gram335_right : Option (Grid 11) := box17503_0_gram335_rightRows.map Grid.ofRows
theorem box17503_0_gram335_right_eq : splitChild? row17503Orientation.signs box17503_0_gram247_right 0 0 1 10 (142622073275567) true = box17503_0_gram335_right := by decide +kernel

theorem box17503_0_gram336_run : box17503_0_gram335_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram335_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram335_left

def box17503_0_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram335_left 0 0 8 10 (-142622073275568) false).map Grid.toRows)
def box17503_0_gram336_left : Option (Grid 11) := box17503_0_gram336_leftRows.map Grid.ofRows
theorem box17503_0_gram336_left_eq : splitChild? row17503Orientation.signs box17503_0_gram335_left 0 0 8 10 (-142622073275568) false = box17503_0_gram336_left := by decide +kernel

def box17503_0_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram335_left 0 0 8 10 (-142622073275568) true).map Grid.toRows)
def box17503_0_gram336_right : Option (Grid 11) := box17503_0_gram336_rightRows.map Grid.ofRows
theorem box17503_0_gram336_right_eq : splitChild? row17503Orientation.signs box17503_0_gram335_left 0 0 8 10 (-142622073275568) true = box17503_0_gram336_right := by decide +kernel

theorem box17503_0_gram374_run : box17503_0_gram336_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram336_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram336_right

def box17503_0_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram336_right 0 0 1 8 (144368974824377) false).map Grid.toRows)
def box17503_0_gram374_left : Option (Grid 11) := box17503_0_gram374_leftRows.map Grid.ofRows
theorem box17503_0_gram374_left_eq : splitChild? row17503Orientation.signs box17503_0_gram336_right 0 0 1 8 (144368974824377) false = box17503_0_gram374_left := by decide +kernel

def box17503_0_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram336_right 0 0 1 8 (144368974824377) true).map Grid.toRows)
def box17503_0_gram374_right : Option (Grid 11) := box17503_0_gram374_rightRows.map Grid.ofRows
theorem box17503_0_gram374_right_eq : splitChild? row17503Orientation.signs box17503_0_gram336_right 0 0 1 8 (144368974824377) true = box17503_0_gram374_right := by decide +kernel

theorem box17503_0_gram375_run : box17503_0_gram374_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram374_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram374_left

def box17503_0_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram374_left 0 0 1 10 (116609310415177) false).map Grid.toRows)
def box17503_0_gram375_left : Option (Grid 11) := box17503_0_gram375_leftRows.map Grid.ofRows
theorem box17503_0_gram375_left_eq : splitChild? row17503Orientation.signs box17503_0_gram374_left 0 0 1 10 (116609310415177) false = box17503_0_gram375_left := by decide +kernel

def box17503_0_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram374_left 0 0 1 10 (116609310415177) true).map Grid.toRows)
def box17503_0_gram375_right : Option (Grid 11) := box17503_0_gram375_rightRows.map Grid.ofRows
theorem box17503_0_gram375_right_eq : splitChild? row17503Orientation.signs box17503_0_gram374_left 0 0 1 10 (116609310415177) true = box17503_0_gram375_right := by decide +kernel

def box17503_0_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram374_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_0_gram428_run0 : Option (Grid 11) := box17503_0_gram428_run0Rows.map Grid.ofRows
theorem box17503_0_gram428_run0_eq : (box17503_0_gram374_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_0_gram428_run0 := by decide +kernel

theorem box17503_0_gram428_run : box17503_0_gram374_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_0_gram428_run0 :=
  box17503_0_gram428_run0_eq

def box17503_0_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram428_run0 0 0 1 10 (116609310415177) false).map Grid.toRows)
def box17503_0_gram428_left : Option (Grid 11) := box17503_0_gram428_leftRows.map Grid.ofRows
theorem box17503_0_gram428_left_eq : splitChild? row17503Orientation.signs box17503_0_gram428_run0 0 0 1 10 (116609310415177) false = box17503_0_gram428_left := by decide +kernel

def box17503_0_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram428_run0 0 0 1 10 (116609310415177) true).map Grid.toRows)
def box17503_0_gram428_right : Option (Grid 11) := box17503_0_gram428_rightRows.map Grid.ofRows
theorem box17503_0_gram428_right_eq : splitChild? row17503Orientation.signs box17503_0_gram428_run0 0 0 1 10 (116609310415177) true = box17503_0_gram428_right := by decide +kernel

theorem box17503_0_gram429_run : box17503_0_gram428_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram428_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram428_left

def box17503_0_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram428_left 0 0 8 10 (-116609310415178) false).map Grid.toRows)
def box17503_0_gram429_left : Option (Grid 11) := box17503_0_gram429_leftRows.map Grid.ofRows
theorem box17503_0_gram429_left_eq : splitChild? row17503Orientation.signs box17503_0_gram428_left 0 0 8 10 (-116609310415178) false = box17503_0_gram429_left := by decide +kernel

def box17503_0_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram428_left 0 0 8 10 (-116609310415178) true).map Grid.toRows)
def box17503_0_gram429_right : Option (Grid 11) := box17503_0_gram429_rightRows.map Grid.ofRows
theorem box17503_0_gram429_right_eq : splitChild? row17503Orientation.signs box17503_0_gram428_left 0 0 8 10 (-116609310415178) true = box17503_0_gram429_right := by decide +kernel

def box17503_0_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram335_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_0_gram491_run0 : Option (Grid 11) := box17503_0_gram491_run0Rows.map Grid.ofRows
theorem box17503_0_gram491_run0_eq : (box17503_0_gram335_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_0_gram491_run0 := by decide +kernel

theorem box17503_0_gram491_run : box17503_0_gram335_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_0_gram491_run0 :=
  box17503_0_gram491_run0_eq

def box17503_0_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram491_run0 0 0 8 10 (-142622073275568) false).map Grid.toRows)
def box17503_0_gram491_left : Option (Grid 11) := box17503_0_gram491_leftRows.map Grid.ofRows
theorem box17503_0_gram491_left_eq : splitChild? row17503Orientation.signs box17503_0_gram491_run0 0 0 8 10 (-142622073275568) false = box17503_0_gram491_left := by decide +kernel

def box17503_0_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram491_run0 0 0 8 10 (-142622073275568) true).map Grid.toRows)
def box17503_0_gram491_right : Option (Grid 11) := box17503_0_gram491_rightRows.map Grid.ofRows
theorem box17503_0_gram491_right_eq : splitChild? row17503Orientation.signs box17503_0_gram491_run0 0 0 8 10 (-142622073275568) true = box17503_0_gram491_right := by decide +kernel

theorem box17503_0_gram501_run : box17503_0_gram491_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram491_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram491_right

def box17503_0_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram491_right 0 0 1 8 (144368974824377) false).map Grid.toRows)
def box17503_0_gram501_left : Option (Grid 11) := box17503_0_gram501_leftRows.map Grid.ofRows
theorem box17503_0_gram501_left_eq : splitChild? row17503Orientation.signs box17503_0_gram491_right 0 0 1 8 (144368974824377) false = box17503_0_gram501_left := by decide +kernel

def box17503_0_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram491_right 0 0 1 8 (144368974824377) true).map Grid.toRows)
def box17503_0_gram501_right : Option (Grid 11) := box17503_0_gram501_rightRows.map Grid.ofRows
theorem box17503_0_gram501_right_eq : splitChild? row17503Orientation.signs box17503_0_gram491_right 0 0 1 8 (144368974824377) true = box17503_0_gram501_right := by decide +kernel

theorem box17503_0_gram502_run : box17503_0_gram501_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram501_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram501_left

def box17503_0_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram501_left 0 0 1 10 (168634836135957) false).map Grid.toRows)
def box17503_0_gram502_left : Option (Grid 11) := box17503_0_gram502_leftRows.map Grid.ofRows
theorem box17503_0_gram502_left_eq : splitChild? row17503Orientation.signs box17503_0_gram501_left 0 0 1 10 (168634836135957) false = box17503_0_gram502_left := by decide +kernel

def box17503_0_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram501_left 0 0 1 10 (168634836135957) true).map Grid.toRows)
def box17503_0_gram502_right : Option (Grid 11) := box17503_0_gram502_rightRows.map Grid.ofRows
theorem box17503_0_gram502_right_eq : splitChild? row17503Orientation.signs box17503_0_gram501_left 0 0 1 10 (168634836135957) true = box17503_0_gram502_right := by decide +kernel

theorem box17503_0_gram552_run : box17503_0_gram246_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram246_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram246_right

def box17503_0_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram246_right 0 0 1 8 (94090350652408) false).map Grid.toRows)
def box17503_0_gram552_left : Option (Grid 11) := box17503_0_gram552_leftRows.map Grid.ofRows
theorem box17503_0_gram552_left_eq : splitChild? row17503Orientation.signs box17503_0_gram246_right 0 0 1 8 (94090350652408) false = box17503_0_gram552_left := by decide +kernel

def box17503_0_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram246_right 0 0 1 8 (94090350652408) true).map Grid.toRows)
def box17503_0_gram552_right : Option (Grid 11) := box17503_0_gram552_rightRows.map Grid.ofRows
theorem box17503_0_gram552_right_eq : splitChild? row17503Orientation.signs box17503_0_gram246_right 0 0 1 8 (94090350652408) true = box17503_0_gram552_right := by decide +kernel

theorem box17503_0_gram580_run : box17503_0_gram552_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram552_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram552_right

def box17503_0_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram552_right 0 0 1 10 (142622073275567) false).map Grid.toRows)
def box17503_0_gram580_left : Option (Grid 11) := box17503_0_gram580_leftRows.map Grid.ofRows
theorem box17503_0_gram580_left_eq : splitChild? row17503Orientation.signs box17503_0_gram552_right 0 0 1 10 (142622073275567) false = box17503_0_gram580_left := by decide +kernel

def box17503_0_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram552_right 0 0 1 10 (142622073275567) true).map Grid.toRows)
def box17503_0_gram580_right : Option (Grid 11) := box17503_0_gram580_rightRows.map Grid.ofRows
theorem box17503_0_gram580_right_eq : splitChild? row17503Orientation.signs box17503_0_gram552_right 0 0 1 10 (142622073275567) true = box17503_0_gram580_right := by decide +kernel

theorem box17503_0_gram581_run : box17503_0_gram580_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram580_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram580_left

def box17503_0_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram580_left 0 0 8 10 (-38571021834008) false).map Grid.toRows)
def box17503_0_gram581_left : Option (Grid 11) := box17503_0_gram581_leftRows.map Grid.ofRows
theorem box17503_0_gram581_left_eq : splitChild? row17503Orientation.signs box17503_0_gram580_left 0 0 8 10 (-38571021834008) false = box17503_0_gram581_left := by decide +kernel

def box17503_0_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram580_left 0 0 8 10 (-38571021834008) true).map Grid.toRows)
def box17503_0_gram581_right : Option (Grid 11) := box17503_0_gram581_rightRows.map Grid.ofRows
theorem box17503_0_gram581_right_eq : splitChild? row17503Orientation.signs box17503_0_gram580_left 0 0 8 10 (-38571021834008) true = box17503_0_gram581_right := by decide +kernel

theorem box17503_0_gram582_run : box17503_0_gram581_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram581_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram581_left

def box17503_0_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram581_left 0 0 1 8 (144368974824377) false).map Grid.toRows)
def box17503_0_gram582_left : Option (Grid 11) := box17503_0_gram582_leftRows.map Grid.ofRows
theorem box17503_0_gram582_left_eq : splitChild? row17503Orientation.signs box17503_0_gram581_left 0 0 1 8 (144368974824377) false = box17503_0_gram582_left := by decide +kernel

def box17503_0_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram581_left 0 0 1 8 (144368974824377) true).map Grid.toRows)
def box17503_0_gram582_right : Option (Grid 11) := box17503_0_gram582_rightRows.map Grid.ofRows
theorem box17503_0_gram582_right_eq : splitChild? row17503Orientation.signs box17503_0_gram581_left 0 0 1 8 (144368974824377) true = box17503_0_gram582_right := by decide +kernel

def box17503_0_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram582_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_0_gram604_run0 : Option (Grid 11) := box17503_0_gram604_run0Rows.map Grid.ofRows
theorem box17503_0_gram604_run0_eq : (box17503_0_gram582_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_0_gram604_run0 := by decide +kernel

theorem box17503_0_gram604_run : box17503_0_gram582_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_0_gram604_run0 :=
  box17503_0_gram604_run0_eq

def box17503_0_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram604_run0 0 0 1 10 (116609310415177) false).map Grid.toRows)
def box17503_0_gram604_left : Option (Grid 11) := box17503_0_gram604_leftRows.map Grid.ofRows
theorem box17503_0_gram604_left_eq : splitChild? row17503Orientation.signs box17503_0_gram604_run0 0 0 1 10 (116609310415177) false = box17503_0_gram604_left := by decide +kernel

def box17503_0_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram604_run0 0 0 1 10 (116609310415177) true).map Grid.toRows)
def box17503_0_gram604_right : Option (Grid 11) := box17503_0_gram604_rightRows.map Grid.ofRows
theorem box17503_0_gram604_right_eq : splitChild? row17503Orientation.signs box17503_0_gram604_run0 0 0 1 10 (116609310415177) true = box17503_0_gram604_right := by decide +kernel

def box17503_0_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram580_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_0_gram690_run0 : Option (Grid 11) := box17503_0_gram690_run0Rows.map Grid.ofRows
theorem box17503_0_gram690_run0_eq : (box17503_0_gram580_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_0_gram690_run0 := by decide +kernel

theorem box17503_0_gram690_run : box17503_0_gram580_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_0_gram690_run0 :=
  box17503_0_gram690_run0_eq

def box17503_0_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram690_run0 0 0 8 10 (-38571021834008) false).map Grid.toRows)
def box17503_0_gram690_left : Option (Grid 11) := box17503_0_gram690_leftRows.map Grid.ofRows
theorem box17503_0_gram690_left_eq : splitChild? row17503Orientation.signs box17503_0_gram690_run0 0 0 8 10 (-38571021834008) false = box17503_0_gram690_left := by decide +kernel

def box17503_0_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram690_run0 0 0 8 10 (-38571021834008) true).map Grid.toRows)
def box17503_0_gram690_right : Option (Grid 11) := box17503_0_gram690_rightRows.map Grid.ofRows
theorem box17503_0_gram690_right_eq : splitChild? row17503Orientation.signs box17503_0_gram690_run0 0 0 8 10 (-38571021834008) true = box17503_0_gram690_right := by decide +kernel

theorem box17503_0_gram691_run : box17503_0_gram690_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram690_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram690_left

def box17503_0_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram690_left 0 0 1 8 (144368974824377) false).map Grid.toRows)
def box17503_0_gram691_left : Option (Grid 11) := box17503_0_gram691_leftRows.map Grid.ofRows
theorem box17503_0_gram691_left_eq : splitChild? row17503Orientation.signs box17503_0_gram690_left 0 0 1 8 (144368974824377) false = box17503_0_gram691_left := by decide +kernel

def box17503_0_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram690_left 0 0 1 8 (144368974824377) true).map Grid.toRows)
def box17503_0_gram691_right : Option (Grid 11) := box17503_0_gram691_rightRows.map Grid.ofRows
theorem box17503_0_gram691_right_eq : splitChild? row17503Orientation.signs box17503_0_gram690_left 0 0 1 8 (144368974824377) true = box17503_0_gram691_right := by decide +kernel

theorem box17503_0_gram692_run : box17503_0_gram691_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram691_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram691_left

def box17503_0_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram691_left 0 0 1 10 (168634836135957) false).map Grid.toRows)
def box17503_0_gram692_left : Option (Grid 11) := box17503_0_gram692_leftRows.map Grid.ofRows
theorem box17503_0_gram692_left_eq : splitChild? row17503Orientation.signs box17503_0_gram691_left 0 0 1 10 (168634836135957) false = box17503_0_gram692_left := by decide +kernel

def box17503_0_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram691_left 0 0 1 10 (168634836135957) true).map Grid.toRows)
def box17503_0_gram692_right : Option (Grid 11) := box17503_0_gram692_rightRows.map Grid.ofRows
theorem box17503_0_gram692_right_eq : splitChild? row17503Orientation.signs box17503_0_gram691_left 0 0 1 10 (168634836135957) true = box17503_0_gram692_right := by decide +kernel

def box17503_0_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram691_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_0_gram749_run0 : Option (Grid 11) := box17503_0_gram749_run0Rows.map Grid.ofRows
theorem box17503_0_gram749_run0_eq : (box17503_0_gram691_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_0_gram749_run0 := by decide +kernel

theorem box17503_0_gram749_run : box17503_0_gram691_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_0_gram749_run0 :=
  box17503_0_gram749_run0_eq

def box17503_0_gram749_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram749_run0 0 0 1 10 (168634836135957) false).map Grid.toRows)
def box17503_0_gram749_left : Option (Grid 11) := box17503_0_gram749_leftRows.map Grid.ofRows
theorem box17503_0_gram749_left_eq : splitChild? row17503Orientation.signs box17503_0_gram749_run0 0 0 1 10 (168634836135957) false = box17503_0_gram749_left := by decide +kernel

def box17503_0_gram749_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram749_run0 0 0 1 10 (168634836135957) true).map Grid.toRows)
def box17503_0_gram749_right : Option (Grid 11) := box17503_0_gram749_rightRows.map Grid.ofRows
theorem box17503_0_gram749_right_eq : splitChild? row17503Orientation.signs box17503_0_gram749_run0 0 0 1 10 (168634836135957) true = box17503_0_gram749_right := by decide +kernel

theorem box17503_0_gram788_run : box17503_0_gram690_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram690_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram690_right

def box17503_0_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram690_right 0 0 1 8 (144368974824377) false).map Grid.toRows)
def box17503_0_gram788_left : Option (Grid 11) := box17503_0_gram788_leftRows.map Grid.ofRows
theorem box17503_0_gram788_left_eq : splitChild? row17503Orientation.signs box17503_0_gram690_right 0 0 1 8 (144368974824377) false = box17503_0_gram788_left := by decide +kernel

def box17503_0_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram690_right 0 0 1 8 (144368974824377) true).map Grid.toRows)
def box17503_0_gram788_right : Option (Grid 11) := box17503_0_gram788_rightRows.map Grid.ofRows
theorem box17503_0_gram788_right_eq : splitChild? row17503Orientation.signs box17503_0_gram690_right 0 0 1 8 (144368974824377) true = box17503_0_gram788_right := by decide +kernel

theorem box17503_0_gram814_run : box17503_0_gram788_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram788_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram788_right

def box17503_0_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram788_right 0 0 1 10 (168634836135957) false).map Grid.toRows)
def box17503_0_gram814_left : Option (Grid 11) := box17503_0_gram814_leftRows.map Grid.ofRows
theorem box17503_0_gram814_left_eq : splitChild? row17503Orientation.signs box17503_0_gram788_right 0 0 1 10 (168634836135957) false = box17503_0_gram814_left := by decide +kernel

def box17503_0_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram788_right 0 0 1 10 (168634836135957) true).map Grid.toRows)
def box17503_0_gram814_right : Option (Grid 11) := box17503_0_gram814_rightRows.map Grid.ofRows
theorem box17503_0_gram814_right_eq : splitChild? row17503Orientation.signs box17503_0_gram788_right 0 0 1 10 (168634836135957) true = box17503_0_gram814_right := by decide +kernel

def box17503_0_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram814_left.bind (run row17503Orientation.signs 5 0x91a451a454a151a851a4))).map Grid.toRows)
def box17503_0_gram815_run0 : Option (Grid 11) := box17503_0_gram815_run0Rows.map Grid.ofRows
theorem box17503_0_gram815_run0_eq : (box17503_0_gram814_left.bind (run row17503Orientation.signs 5 0x91a451a454a151a851a4)) = box17503_0_gram815_run0 := by decide +kernel

theorem box17503_0_gram815_run : box17503_0_gram814_left.bind (run row17503Orientation.signs 5 0x91a451a454a151a851a4) = box17503_0_gram815_run0 :=
  box17503_0_gram815_run0_eq

def box17503_0_gram815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram815_run0 0 0 8 10 (-12558258973618) false).map Grid.toRows)
def box17503_0_gram815_left : Option (Grid 11) := box17503_0_gram815_leftRows.map Grid.ofRows
theorem box17503_0_gram815_left_eq : splitChild? row17503Orientation.signs box17503_0_gram815_run0 0 0 8 10 (-12558258973618) false = box17503_0_gram815_left := by decide +kernel

def box17503_0_gram815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram815_run0 0 0 8 10 (-12558258973618) true).map Grid.toRows)
def box17503_0_gram815_right : Option (Grid 11) := box17503_0_gram815_rightRows.map Grid.ofRows
theorem box17503_0_gram815_right_eq : splitChild? row17503Orientation.signs box17503_0_gram815_run0 0 0 8 10 (-12558258973618) true = box17503_0_gram815_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
