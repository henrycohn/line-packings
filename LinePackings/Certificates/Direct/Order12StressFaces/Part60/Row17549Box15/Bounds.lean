module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17549 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17549_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17549Pattern row17549Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box17549_15_start : Option (Grid 12) := box17549_15_startRows.map Grid.ofRows
theorem box17549_15_start_eq : (some (angleStart row17549Pattern row17549Cuts (209329421742506, 209698857649439))) = box17549_15_start := by decide +kernel

def box17549_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_15_start.bind (run row17549Orientation.signs 1 0x97a5))).map Grid.toRows)
def box17549_15_gram0_run0 : Option (Grid 12) := box17549_15_gram0_run0Rows.map Grid.ofRows
theorem box17549_15_gram0_run0_eq : (box17549_15_start.bind (run row17549Orientation.signs 1 0x97a5)) = box17549_15_gram0_run0 := by decide +kernel

theorem box17549_15_gram0_run : box17549_15_start.bind (run row17549Orientation.signs 1 0x97a5) = box17549_15_gram0_run0 :=
  box17549_15_gram0_run0_eq

def box17549_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_15_gram0_run0 0 0 1 5 (121726370613165) false).map Grid.toRows)
def box17549_15_gram0_left : Option (Grid 12) := box17549_15_gram0_leftRows.map Grid.ofRows
theorem box17549_15_gram0_left_eq : splitChild? row17549Orientation.signs box17549_15_gram0_run0 0 0 1 5 (121726370613165) false = box17549_15_gram0_left := by decide +kernel

def box17549_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_15_gram0_run0 0 0 1 5 (121726370613165) true).map Grid.toRows)
def box17549_15_gram0_right : Option (Grid 12) := box17549_15_gram0_rightRows.map Grid.ofRows
theorem box17549_15_gram0_right_eq : splitChild? row17549Orientation.signs box17549_15_gram0_run0 0 0 1 5 (121726370613165) true = box17549_15_gram0_right := by decide +kernel

theorem box17549_15_gram4_run : box17549_15_gram0_right.bind (run row17549Orientation.signs 0 0x0) = box17549_15_gram0_right :=
  run_from_zero row17549Orientation.signs 0 box17549_15_gram0_right

def box17549_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_15_gram0_right 0 0 1 2 (93259581437970) false).map Grid.toRows)
def box17549_15_gram4_left : Option (Grid 12) := box17549_15_gram4_leftRows.map Grid.ofRows
theorem box17549_15_gram4_left_eq : splitChild? row17549Orientation.signs box17549_15_gram0_right 0 0 1 2 (93259581437970) false = box17549_15_gram4_left := by decide +kernel

def box17549_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_15_gram0_right 0 0 1 2 (93259581437970) true).map Grid.toRows)
def box17549_15_gram4_right : Option (Grid 12) := box17549_15_gram4_rightRows.map Grid.ofRows
theorem box17549_15_gram4_right_eq : splitChild? row17549Orientation.signs box17549_15_gram0_right 0 0 1 2 (93259581437970) true = box17549_15_gram4_right := by decide +kernel

def box17549_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_15_gram4_left.bind (run row17549Orientation.signs 2 0x40313210))).map Grid.toRows)
def box17549_15_gram5_run0 : Option (Grid 12) := box17549_15_gram5_run0Rows.map Grid.ofRows
theorem box17549_15_gram5_run0_eq : (box17549_15_gram4_left.bind (run row17549Orientation.signs 2 0x40313210)) = box17549_15_gram5_run0 := by decide +kernel

theorem box17549_15_gram5_run : box17549_15_gram4_left.bind (run row17549Orientation.signs 2 0x40313210) = box17549_15_gram5_run0 :=
  box17549_15_gram5_run0_eq

def box17549_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_15_gram5_run0 0 0 1 5 (165712614131302) false).map Grid.toRows)
def box17549_15_gram5_left : Option (Grid 12) := box17549_15_gram5_leftRows.map Grid.ofRows
theorem box17549_15_gram5_left_eq : splitChild? row17549Orientation.signs box17549_15_gram5_run0 0 0 1 5 (165712614131302) false = box17549_15_gram5_left := by decide +kernel

def box17549_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_15_gram5_run0 0 0 1 5 (165712614131302) true).map Grid.toRows)
def box17549_15_gram5_right : Option (Grid 12) := box17549_15_gram5_rightRows.map Grid.ofRows
theorem box17549_15_gram5_right_eq : splitChild? row17549Orientation.signs box17549_15_gram5_run0 0 0 1 5 (165712614131302) true = box17549_15_gram5_right := by decide +kernel

def box17549_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_15_gram5_left.bind (run row17549Orientation.signs 1 0x5310))).map Grid.toRows)
def box17549_15_gram6_run0 : Option (Grid 12) := box17549_15_gram6_run0Rows.map Grid.ofRows
theorem box17549_15_gram6_run0_eq : (box17549_15_gram5_left.bind (run row17549Orientation.signs 1 0x5310)) = box17549_15_gram6_run0 := by decide +kernel

theorem box17549_15_gram6_run : box17549_15_gram5_left.bind (run row17549Orientation.signs 1 0x5310) = box17549_15_gram6_run0 :=
  box17549_15_gram6_run0_eq

def box17549_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_15_gram6_run0 0 0 1 2 (61567976695786) false).map Grid.toRows)
def box17549_15_gram6_left : Option (Grid 12) := box17549_15_gram6_leftRows.map Grid.ofRows
theorem box17549_15_gram6_left_eq : splitChild? row17549Orientation.signs box17549_15_gram6_run0 0 0 1 2 (61567976695786) false = box17549_15_gram6_left := by decide +kernel

def box17549_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_15_gram6_run0 0 0 1 2 (61567976695786) true).map Grid.toRows)
def box17549_15_gram6_right : Option (Grid 12) := box17549_15_gram6_rightRows.map Grid.ofRows
theorem box17549_15_gram6_right_eq : splitChild? row17549Orientation.signs box17549_15_gram6_run0 0 0 1 2 (61567976695786) true = box17549_15_gram6_right := by decide +kernel

theorem box17549_15_gram29_run : box17549_15_gram5_right.bind (run row17549Orientation.signs 0 0x0) = box17549_15_gram5_right :=
  run_from_zero row17549Orientation.signs 0 box17549_15_gram5_right

def box17549_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_15_gram5_right 0 0 1 2 (62919369093502) false).map Grid.toRows)
def box17549_15_gram29_left : Option (Grid 12) := box17549_15_gram29_leftRows.map Grid.ofRows
theorem box17549_15_gram29_left_eq : splitChild? row17549Orientation.signs box17549_15_gram5_right 0 0 1 2 (62919369093502) false = box17549_15_gram29_left := by decide +kernel

def box17549_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_15_gram5_right 0 0 1 2 (62919369093502) true).map Grid.toRows)
def box17549_15_gram29_right : Option (Grid 12) := box17549_15_gram29_rightRows.map Grid.ofRows
theorem box17549_15_gram29_right_eq : splitChild? row17549Orientation.signs box17549_15_gram5_right 0 0 1 2 (62919369093502) true = box17549_15_gram29_right := by decide +kernel

theorem box17549_15_gram39_run : box17549_15_gram29_right.bind (run row17549Orientation.signs 0 0x0) = box17549_15_gram29_right :=
  run_from_zero row17549Orientation.signs 0 box17549_15_gram29_right

def box17549_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_15_gram29_right 0 0 1 5 (187705735890370) false).map Grid.toRows)
def box17549_15_gram39_left : Option (Grid 12) := box17549_15_gram39_leftRows.map Grid.ofRows
theorem box17549_15_gram39_left_eq : splitChild? row17549Orientation.signs box17549_15_gram29_right 0 0 1 5 (187705735890370) false = box17549_15_gram39_left := by decide +kernel

def box17549_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_15_gram29_right 0 0 1 5 (187705735890370) true).map Grid.toRows)
def box17549_15_gram39_right : Option (Grid 12) := box17549_15_gram39_rightRows.map Grid.ofRows
theorem box17549_15_gram39_right_eq : splitChild? row17549Orientation.signs box17549_15_gram29_right 0 0 1 5 (187705735890370) true = box17549_15_gram39_right := by decide +kernel

def box17549_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_15_gram39_left.bind (run row17549Orientation.signs 4 0xb1544251b5215310))).map Grid.toRows)
def box17549_15_gram40_run0 : Option (Grid 12) := box17549_15_gram40_run0Rows.map Grid.ofRows
theorem box17549_15_gram40_run0_eq : (box17549_15_gram39_left.bind (run row17549Orientation.signs 4 0xb1544251b5215310)) = box17549_15_gram40_run0 := by decide +kernel

theorem box17549_15_gram40_run : box17549_15_gram39_left.bind (run row17549Orientation.signs 4 0xb1544251b5215310) = box17549_15_gram40_run0 :=
  box17549_15_gram40_run0_eq

def box17549_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_15_gram40_run0 0 0 1 2 (78089475265736) false).map Grid.toRows)
def box17549_15_gram40_left : Option (Grid 12) := box17549_15_gram40_leftRows.map Grid.ofRows
theorem box17549_15_gram40_left_eq : splitChild? row17549Orientation.signs box17549_15_gram40_run0 0 0 1 2 (78089475265736) false = box17549_15_gram40_left := by decide +kernel

def box17549_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_15_gram40_run0 0 0 1 2 (78089475265736) true).map Grid.toRows)
def box17549_15_gram40_right : Option (Grid 12) := box17549_15_gram40_rightRows.map Grid.ofRows
theorem box17549_15_gram40_right_eq : splitChild? row17549Orientation.signs box17549_15_gram40_run0 0 0 1 2 (78089475265736) true = box17549_15_gram40_right := by decide +kernel

def box17549_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_15_gram39_right.bind (run row17549Orientation.signs 3 0x531042515021))).map Grid.toRows)
def box17549_15_gram57_run0 : Option (Grid 12) := box17549_15_gram57_run0Rows.map Grid.ofRows
theorem box17549_15_gram57_run0_eq : (box17549_15_gram39_right.bind (run row17549Orientation.signs 3 0x531042515021)) = box17549_15_gram57_run0 := by decide +kernel

theorem box17549_15_gram57_run : box17549_15_gram39_right.bind (run row17549Orientation.signs 3 0x531042515021) = box17549_15_gram57_run0 :=
  box17549_15_gram57_run0_eq

def box17549_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_15_gram57_run0 0 0 1 2 (78089475265736) false).map Grid.toRows)
def box17549_15_gram57_left : Option (Grid 12) := box17549_15_gram57_leftRows.map Grid.ofRows
theorem box17549_15_gram57_left_eq : splitChild? row17549Orientation.signs box17549_15_gram57_run0 0 0 1 2 (78089475265736) false = box17549_15_gram57_left := by decide +kernel

def box17549_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_15_gram57_run0 0 0 1 2 (78089475265736) true).map Grid.toRows)
def box17549_15_gram57_right : Option (Grid 12) := box17549_15_gram57_rightRows.map Grid.ofRows
theorem box17549_15_gram57_right_eq : splitChild? row17549Orientation.signs box17549_15_gram57_run0 0 0 1 2 (78089475265736) true = box17549_15_gram57_right := by decide +kernel

def box17549_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_15_gram57_right.bind (run row17549Orientation.signs 6 0x732171207032853143213210))).map Grid.toRows)
def box17549_15_gram61_run0 : Option (Grid 12) := box17549_15_gram61_run0Rows.map Grid.ofRows
theorem box17549_15_gram61_run0_eq : (box17549_15_gram57_right.bind (run row17549Orientation.signs 6 0x732171207032853143213210)) = box17549_15_gram61_run0 := by decide +kernel

theorem box17549_15_gram61_run : box17549_15_gram57_right.bind (run row17549Orientation.signs 6 0x732171207032853143213210) = box17549_15_gram61_run0 :=
  box17549_15_gram61_run0_eq

def box17549_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_15_gram61_run0 0 0 1 5 (198412838447148) false).map Grid.toRows)
def box17549_15_gram61_left : Option (Grid 12) := box17549_15_gram61_leftRows.map Grid.ofRows
theorem box17549_15_gram61_left_eq : splitChild? row17549Orientation.signs box17549_15_gram61_run0 0 0 1 5 (198412838447148) false = box17549_15_gram61_left := by decide +kernel

def box17549_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_15_gram61_run0 0 0 1 5 (198412838447148) true).map Grid.toRows)
def box17549_15_gram61_right : Option (Grid 12) := box17549_15_gram61_rightRows.map Grid.ofRows
theorem box17549_15_gram61_right_eq : splitChild? row17549Orientation.signs box17549_15_gram61_run0 0 0 1 5 (198412838447148) true = box17549_15_gram61_right := by decide +kernel

def box17549_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_15_gram4_right.bind (run row17549Orientation.signs 32 0x732143212130712032108132703282b18231213032102130321021303210426564b221303210426551626452615221303210426564b261b221303210426564b2213053203210))).map Grid.toRows)
def box17549_15_gram72_run0 : Option (Grid 12) := box17549_15_gram72_run0Rows.map Grid.ofRows
theorem box17549_15_gram72_run0_eq : (box17549_15_gram4_right.bind (run row17549Orientation.signs 32 0x732143212130712032108132703282b18231213032102130321021303210426564b221303210426551626452615221303210426564b261b221303210426564b2213053203210)) = box17549_15_gram72_run0 := by decide +kernel

def box17549_15_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_15_gram72_run0.bind (run row17549Orientation.signs 3 0x732143212130))).map Grid.toRows)
def box17549_15_gram72_run32 : Option (Grid 12) := box17549_15_gram72_run32Rows.map Grid.ofRows
theorem box17549_15_gram72_run32_eq : (box17549_15_gram72_run0.bind (run row17549Orientation.signs 3 0x732143212130)) = box17549_15_gram72_run32 := by decide +kernel

theorem box17549_15_gram72_run : box17549_15_gram4_right.bind (run row17549Orientation.signs 35 0x732143212130712032108132703282b18231213032102130321021303210426564b221303210426551626452615221303210426564b261b221303210426564b2213053203210) = box17549_15_gram72_run32 :=
  run_from_eq row17549Orientation.signs 32 3 0x732143212130712032108132703282b18231213032102130321021303210426564b221303210426551626452615221303210426564b261b221303210426564b2213053203210 box17549_15_gram72_run0_eq (box17549_15_gram72_run32_eq)

def box17549_15_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_15_gram72_run32 0 0 1 5 (170289576734557) false).map Grid.toRows)
def box17549_15_gram72_left : Option (Grid 12) := box17549_15_gram72_leftRows.map Grid.ofRows
theorem box17549_15_gram72_left_eq : splitChild? row17549Orientation.signs box17549_15_gram72_run32 0 0 1 5 (170289576734557) false = box17549_15_gram72_left := by decide +kernel

def box17549_15_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_15_gram72_run32 0 0 1 5 (170289576734557) true).map Grid.toRows)
def box17549_15_gram72_right : Option (Grid 12) := box17549_15_gram72_rightRows.map Grid.ofRows
theorem box17549_15_gram72_right_eq : splitChild? row17549Orientation.signs box17549_15_gram72_run32 0 0 1 5 (170289576734557) true = box17549_15_gram72_right := by decide +kernel

theorem box17549_15_gram74_run : box17549_15_gram72_right.bind (run row17549Orientation.signs 0 0x0) = box17549_15_gram72_right :=
  run_from_zero row17549Orientation.signs 0 box17549_15_gram72_right

def box17549_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_15_gram72_right 0 0 1 5 (189994217191998) false).map Grid.toRows)
def box17549_15_gram74_left : Option (Grid 12) := box17549_15_gram74_leftRows.map Grid.ofRows
theorem box17549_15_gram74_left_eq : splitChild? row17549Orientation.signs box17549_15_gram72_right 0 0 1 5 (189994217191998) false = box17549_15_gram74_left := by decide +kernel

def box17549_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_15_gram72_right 0 0 1 5 (189994217191998) true).map Grid.toRows)
def box17549_15_gram74_right : Option (Grid 12) := box17549_15_gram74_rightRows.map Grid.ofRows
theorem box17549_15_gram74_right_eq : splitChild? row17549Orientation.signs box17549_15_gram72_right 0 0 1 5 (189994217191998) true = box17549_15_gram74_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
