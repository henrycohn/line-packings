module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12184 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12184_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12184Pattern row12184Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box12184_15_start : Option (Grid 12) := box12184_15_startRows.map Grid.ofRows
theorem box12184_15_start_eq : (some (angleStart row12184Pattern row12184Cuts (209329421742506, 209698857649439))) = box12184_15_start := by decide +kernel

def box12184_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_start.bind (run row12184Orientation.signs 13 0x321072baa2b5b26565b221303210b3a853a751a782b6b2652130))).map Grid.toRows)
def box12184_15_gram0_run0 : Option (Grid 12) := box12184_15_gram0_run0Rows.map Grid.ofRows
theorem box12184_15_gram0_run0_eq : (box12184_15_start.bind (run row12184Orientation.signs 13 0x321072baa2b5b26565b221303210b3a853a751a782b6b2652130)) = box12184_15_gram0_run0 := by decide +kernel

theorem box12184_15_gram0_run : box12184_15_start.bind (run row12184Orientation.signs 13 0x321072baa2b5b26565b221303210b3a853a751a782b6b2652130) = box12184_15_gram0_run0 :=
  box12184_15_gram0_run0_eq

def box12184_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram0_run0 0 0 0 5 (119787614801520) false).map Grid.toRows)
def box12184_15_gram0_left : Option (Grid 12) := box12184_15_gram0_leftRows.map Grid.ofRows
theorem box12184_15_gram0_left_eq : splitChild? row12184Orientation.signs box12184_15_gram0_run0 0 0 0 5 (119787614801520) false = box12184_15_gram0_left := by decide +kernel

def box12184_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram0_run0 0 0 0 5 (119787614801520) true).map Grid.toRows)
def box12184_15_gram0_right : Option (Grid 12) := box12184_15_gram0_rightRows.map Grid.ofRows
theorem box12184_15_gram0_right_eq : splitChild? row12184Orientation.signs box12184_15_gram0_run0 0 0 0 5 (119787614801520) true = box12184_15_gram0_right := by decide +kernel

def box12184_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram0_right.bind (run row12184Orientation.signs 2 0xa0526052))).map Grid.toRows)
def box12184_15_gram18_run0 : Option (Grid 12) := box12184_15_gram18_run0Rows.map Grid.ofRows
theorem box12184_15_gram18_run0_eq : (box12184_15_gram0_right.bind (run row12184Orientation.signs 2 0xa0526052)) = box12184_15_gram18_run0 := by decide +kernel

theorem box12184_15_gram18_run : box12184_15_gram0_right.bind (run row12184Orientation.signs 2 0xa0526052) = box12184_15_gram18_run0 :=
  box12184_15_gram18_run0_eq

def box12184_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram18_run0 0 0 0 7 (121726370613165) false).map Grid.toRows)
def box12184_15_gram18_left : Option (Grid 12) := box12184_15_gram18_leftRows.map Grid.ofRows
theorem box12184_15_gram18_left_eq : splitChild? row12184Orientation.signs box12184_15_gram18_run0 0 0 0 7 (121726370613165) false = box12184_15_gram18_left := by decide +kernel

def box12184_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram18_run0 0 0 0 7 (121726370613165) true).map Grid.toRows)
def box12184_15_gram18_right : Option (Grid 12) := box12184_15_gram18_rightRows.map Grid.ofRows
theorem box12184_15_gram18_right_eq : splitChild? row12184Orientation.signs box12184_15_gram18_run0 0 0 0 7 (121726370613165) true = box12184_15_gram18_right := by decide +kernel

theorem box12184_15_gram19_run : box12184_15_gram18_left.bind (run row12184Orientation.signs 0 0x0) = box12184_15_gram18_left :=
  run_from_zero row12184Orientation.signs 0 box12184_15_gram18_left

def box12184_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram18_left 0 0 0 5 (164743236225479) false).map Grid.toRows)
def box12184_15_gram19_left : Option (Grid 12) := box12184_15_gram19_leftRows.map Grid.ofRows
theorem box12184_15_gram19_left_eq : splitChild? row12184Orientation.signs box12184_15_gram18_left 0 0 0 5 (164743236225479) false = box12184_15_gram19_left := by decide +kernel

def box12184_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram18_left 0 0 0 5 (164743236225479) true).map Grid.toRows)
def box12184_15_gram19_right : Option (Grid 12) := box12184_15_gram19_rightRows.map Grid.ofRows
theorem box12184_15_gram19_right_eq : splitChild? row12184Orientation.signs box12184_15_gram18_left 0 0 0 5 (164743236225479) true = box12184_15_gram19_right := by decide +kernel

def box12184_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram19_right.bind (run row12184Orientation.signs 2 0xa0526052))).map Grid.toRows)
def box12184_15_gram25_run0 : Option (Grid 12) := box12184_15_gram25_run0Rows.map Grid.ofRows
theorem box12184_15_gram25_run0_eq : (box12184_15_gram19_right.bind (run row12184Orientation.signs 2 0xa0526052)) = box12184_15_gram25_run0 := by decide +kernel

theorem box12184_15_gram25_run : box12184_15_gram19_right.bind (run row12184Orientation.signs 2 0xa0526052) = box12184_15_gram25_run0 :=
  box12184_15_gram25_run0_eq

def box12184_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram25_run0 0 0 0 7 (77740127095028) false).map Grid.toRows)
def box12184_15_gram25_left : Option (Grid 12) := box12184_15_gram25_leftRows.map Grid.ofRows
theorem box12184_15_gram25_left_eq : splitChild? row12184Orientation.signs box12184_15_gram25_run0 0 0 0 7 (77740127095028) false = box12184_15_gram25_left := by decide +kernel

def box12184_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram25_run0 0 0 0 7 (77740127095028) true).map Grid.toRows)
def box12184_15_gram25_right : Option (Grid 12) := box12184_15_gram25_rightRows.map Grid.ofRows
theorem box12184_15_gram25_right_eq : splitChild? row12184Orientation.signs box12184_15_gram25_run0 0 0 0 7 (77740127095028) true = box12184_15_gram25_right := by decide +kernel

def box12184_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram25_right.bind (run row12184Orientation.signs 1 0x2170))).map Grid.toRows)
def box12184_15_gram29_run0 : Option (Grid 12) := box12184_15_gram29_run0Rows.map Grid.ofRows
theorem box12184_15_gram29_run0_eq : (box12184_15_gram25_right.bind (run row12184Orientation.signs 1 0x2170)) = box12184_15_gram29_run0 := by decide +kernel

theorem box12184_15_gram29_run : box12184_15_gram25_right.bind (run row12184Orientation.signs 1 0x2170) = box12184_15_gram29_run0 :=
  box12184_15_gram29_run0_eq

def box12184_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram29_run0 0 0 0 5 (187221046937459) false).map Grid.toRows)
def box12184_15_gram29_left : Option (Grid 12) := box12184_15_gram29_leftRows.map Grid.ofRows
theorem box12184_15_gram29_left_eq : splitChild? row12184Orientation.signs box12184_15_gram29_run0 0 0 0 5 (187221046937459) false = box12184_15_gram29_left := by decide +kernel

def box12184_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram29_run0 0 0 0 5 (187221046937459) true).map Grid.toRows)
def box12184_15_gram29_right : Option (Grid 12) := box12184_15_gram29_rightRows.map Grid.ofRows
theorem box12184_15_gram29_right_eq : splitChild? row12184Orientation.signs box12184_15_gram29_run0 0 0 0 5 (187221046937459) true = box12184_15_gram29_right := by decide +kernel

def box12184_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram29_right.bind (run row12184Orientation.signs 1 0x6120))).map Grid.toRows)
def box12184_15_gram41_run0 : Option (Grid 12) := box12184_15_gram41_run0Rows.map Grid.ofRows
theorem box12184_15_gram41_run0_eq : (box12184_15_gram29_right.bind (run row12184Orientation.signs 1 0x6120)) = box12184_15_gram41_run0 := by decide +kernel

theorem box12184_15_gram41_run : box12184_15_gram29_right.bind (run row12184Orientation.signs 1 0x6120) = box12184_15_gram41_run0 :=
  box12184_15_gram41_run0_eq

def box12184_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram41_run0 0 0 0 7 (99733248854096) false).map Grid.toRows)
def box12184_15_gram41_left : Option (Grid 12) := box12184_15_gram41_leftRows.map Grid.ofRows
theorem box12184_15_gram41_left_eq : splitChild? row12184Orientation.signs box12184_15_gram41_run0 0 0 0 7 (99733248854096) false = box12184_15_gram41_left := by decide +kernel

def box12184_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram41_run0 0 0 0 7 (99733248854096) true).map Grid.toRows)
def box12184_15_gram41_right : Option (Grid 12) := box12184_15_gram41_rightRows.map Grid.ofRows
theorem box12184_15_gram41_right_eq : splitChild? row12184Orientation.signs box12184_15_gram41_run0 0 0 0 7 (99733248854096) true = box12184_15_gram41_right := by decide +kernel

def box12184_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram41_right.bind (run row12184Orientation.signs 2 0x60757130))).map Grid.toRows)
def box12184_15_gram47_run0 : Option (Grid 12) := box12184_15_gram47_run0Rows.map Grid.ofRows
theorem box12184_15_gram47_run0_eq : (box12184_15_gram41_right.bind (run row12184Orientation.signs 2 0x60757130)) = box12184_15_gram47_run0 := by decide +kernel

theorem box12184_15_gram47_run : box12184_15_gram41_right.bind (run row12184Orientation.signs 2 0x60757130) = box12184_15_gram47_run0 :=
  box12184_15_gram47_run0_eq

def box12184_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram47_run0 0 0 0 5 (198459952293449) false).map Grid.toRows)
def box12184_15_gram47_left : Option (Grid 12) := box12184_15_gram47_leftRows.map Grid.ofRows
theorem box12184_15_gram47_left_eq : splitChild? row12184Orientation.signs box12184_15_gram47_run0 0 0 0 5 (198459952293449) false = box12184_15_gram47_left := by decide +kernel

def box12184_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram47_run0 0 0 0 5 (198459952293449) true).map Grid.toRows)
def box12184_15_gram47_right : Option (Grid 12) := box12184_15_gram47_rightRows.map Grid.ofRows
theorem box12184_15_gram47_right_eq : splitChild? row12184Orientation.signs box12184_15_gram47_run0 0 0 0 5 (198459952293449) true = box12184_15_gram47_right := by decide +kernel

theorem box12184_15_gram60_run : box12184_15_gram18_right.bind (run row12184Orientation.signs 0 0x0) = box12184_15_gram18_right :=
  run_from_zero row12184Orientation.signs 0 box12184_15_gram18_right

def box12184_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram18_right 0 0 0 5 (164743236225479) false).map Grid.toRows)
def box12184_15_gram60_left : Option (Grid 12) := box12184_15_gram60_leftRows.map Grid.ofRows
theorem box12184_15_gram60_left_eq : splitChild? row12184Orientation.signs box12184_15_gram18_right 0 0 0 5 (164743236225479) false = box12184_15_gram60_left := by decide +kernel

def box12184_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram18_right 0 0 0 5 (164743236225479) true).map Grid.toRows)
def box12184_15_gram60_right : Option (Grid 12) := box12184_15_gram60_rightRows.map Grid.ofRows
theorem box12184_15_gram60_right_eq : splitChild? row12184Orientation.signs box12184_15_gram18_right 0 0 0 5 (164743236225479) true = box12184_15_gram60_right := by decide +kernel

theorem box12184_15_gram61_run : box12184_15_gram60_left.bind (run row12184Orientation.signs 0 0x0) = box12184_15_gram60_left :=
  run_from_zero row12184Orientation.signs 0 box12184_15_gram60_left

def box12184_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram60_left 0 0 0 7 (165712614131302) false).map Grid.toRows)
def box12184_15_gram61_left : Option (Grid 12) := box12184_15_gram61_leftRows.map Grid.ofRows
theorem box12184_15_gram61_left_eq : splitChild? row12184Orientation.signs box12184_15_gram60_left 0 0 0 7 (165712614131302) false = box12184_15_gram61_left := by decide +kernel

def box12184_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram60_left 0 0 0 7 (165712614131302) true).map Grid.toRows)
def box12184_15_gram61_right : Option (Grid 12) := box12184_15_gram61_rightRows.map Grid.ofRows
theorem box12184_15_gram61_right_eq : splitChild? row12184Orientation.signs box12184_15_gram60_left 0 0 0 7 (165712614131302) true = box12184_15_gram61_right := by decide +kernel

def box12184_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram61_right.bind (run row12184Orientation.signs 2 0x63706075))).map Grid.toRows)
def box12184_15_gram83_run0 : Option (Grid 12) := box12184_15_gram83_run0Rows.map Grid.ofRows
theorem box12184_15_gram83_run0_eq : (box12184_15_gram61_right.bind (run row12184Orientation.signs 2 0x63706075)) = box12184_15_gram83_run0 := by decide +kernel

theorem box12184_15_gram83_run : box12184_15_gram61_right.bind (run row12184Orientation.signs 2 0x63706075) = box12184_15_gram83_run0 :=
  box12184_15_gram83_run0_eq

def box12184_15_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram83_run0 0 0 0 5 (142265425513499) false).map Grid.toRows)
def box12184_15_gram83_left : Option (Grid 12) := box12184_15_gram83_leftRows.map Grid.ofRows
theorem box12184_15_gram83_left_eq : splitChild? row12184Orientation.signs box12184_15_gram83_run0 0 0 0 5 (142265425513499) false = box12184_15_gram83_left := by decide +kernel

def box12184_15_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram83_run0 0 0 0 5 (142265425513499) true).map Grid.toRows)
def box12184_15_gram83_right : Option (Grid 12) := box12184_15_gram83_rightRows.map Grid.ofRows
theorem box12184_15_gram83_right_eq : splitChild? row12184Orientation.signs box12184_15_gram83_run0 0 0 0 5 (142265425513499) true = box12184_15_gram83_right := by decide +kernel

def box12184_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram60_right.bind (run row12184Orientation.signs 1 0x6075))).map Grid.toRows)
def box12184_15_gram102_run0 : Option (Grid 12) := box12184_15_gram102_run0Rows.map Grid.ofRows
theorem box12184_15_gram102_run0_eq : (box12184_15_gram60_right.bind (run row12184Orientation.signs 1 0x6075)) = box12184_15_gram102_run0 := by decide +kernel

theorem box12184_15_gram102_run : box12184_15_gram60_right.bind (run row12184Orientation.signs 1 0x6075) = box12184_15_gram102_run0 :=
  box12184_15_gram102_run0_eq

def box12184_15_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram102_run0 0 0 0 7 (161602142945513) false).map Grid.toRows)
def box12184_15_gram102_left : Option (Grid 12) := box12184_15_gram102_leftRows.map Grid.ofRows
theorem box12184_15_gram102_left_eq : splitChild? row12184Orientation.signs box12184_15_gram102_run0 0 0 0 7 (161602142945513) false = box12184_15_gram102_left := by decide +kernel

def box12184_15_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram102_run0 0 0 0 7 (161602142945513) true).map Grid.toRows)
def box12184_15_gram102_right : Option (Grid 12) := box12184_15_gram102_rightRows.map Grid.ofRows
theorem box12184_15_gram102_right_eq : splitChild? row12184Orientation.signs box12184_15_gram102_run0 0 0 0 7 (161602142945513) true = box12184_15_gram102_right := by decide +kernel

theorem box12184_15_gram103_run : box12184_15_gram102_left.bind (run row12184Orientation.signs 0 0x0) = box12184_15_gram102_left :=
  run_from_zero row12184Orientation.signs 0 box12184_15_gram102_left

def box12184_15_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram102_left 0 0 0 5 (187221046937459) false).map Grid.toRows)
def box12184_15_gram103_left : Option (Grid 12) := box12184_15_gram103_leftRows.map Grid.ofRows
theorem box12184_15_gram103_left_eq : splitChild? row12184Orientation.signs box12184_15_gram102_left 0 0 0 5 (187221046937459) false = box12184_15_gram103_left := by decide +kernel

def box12184_15_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram102_left 0 0 0 5 (187221046937459) true).map Grid.toRows)
def box12184_15_gram103_right : Option (Grid 12) := box12184_15_gram103_rightRows.map Grid.ofRows
theorem box12184_15_gram103_right_eq : splitChild? row12184Orientation.signs box12184_15_gram102_left 0 0 0 5 (187221046937459) true = box12184_15_gram103_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
