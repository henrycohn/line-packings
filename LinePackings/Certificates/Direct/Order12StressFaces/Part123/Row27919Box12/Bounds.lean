module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27919 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27919_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27919Pattern row27919Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box27919_12_start : Option (Grid 12) := box27919_12_startRows.map Grid.ofRows
theorem box27919_12_start_eq : (some (angleStart row27919Pattern row27919Cuts (208221114021707, 208590549928640))) = box27919_12_start := by decide +kernel

def box27919_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_start.bind (run row27919Orientation.signs 2 0x92b5b152))).map Grid.toRows)
def box27919_12_gram0_run0 : Option (Grid 12) := box27919_12_gram0_run0Rows.map Grid.ofRows
theorem box27919_12_gram0_run0_eq : (box27919_12_start.bind (run row27919Orientation.signs 2 0x92b5b152)) = box27919_12_gram0_run0 := by decide +kernel

theorem box27919_12_gram0_run : box27919_12_start.bind (run row27919Orientation.signs 2 0x92b5b152) = box27919_12_gram0_run0 :=
  box27919_12_gram0_run0_eq

def box27919_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram0_run0 0 0 3 7 (117010012926399) false).map Grid.toRows)
def box27919_12_gram0_left : Option (Grid 12) := box27919_12_gram0_leftRows.map Grid.ofRows
theorem box27919_12_gram0_left_eq : splitChild? row27919Orientation.signs box27919_12_gram0_run0 0 0 3 7 (117010012926399) false = box27919_12_gram0_left := by decide +kernel

def box27919_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram0_run0 0 0 3 7 (117010012926399) true).map Grid.toRows)
def box27919_12_gram0_right : Option (Grid 12) := box27919_12_gram0_rightRows.map Grid.ofRows
theorem box27919_12_gram0_right_eq : splitChild? row27919Orientation.signs box27919_12_gram0_run0 0 0 3 7 (117010012926399) true = box27919_12_gram0_right := by decide +kernel

theorem box27919_12_gram1_run : box27919_12_gram0_left.bind (run row27919Orientation.signs 0 0x0) = box27919_12_gram0_left :=
  run_from_zero row27919Orientation.signs 0 box27919_12_gram0_left

def box27919_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram0_left 0 0 1 7 (-115134239152676) false).map Grid.toRows)
def box27919_12_gram1_left : Option (Grid 12) := box27919_12_gram1_leftRows.map Grid.ofRows
theorem box27919_12_gram1_left_eq : splitChild? row27919Orientation.signs box27919_12_gram0_left 0 0 1 7 (-115134239152676) false = box27919_12_gram1_left := by decide +kernel

def box27919_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram0_left 0 0 1 7 (-115134239152676) true).map Grid.toRows)
def box27919_12_gram1_right : Option (Grid 12) := box27919_12_gram1_rightRows.map Grid.ofRows
theorem box27919_12_gram1_right_eq : splitChild? row27919Orientation.signs box27919_12_gram0_left 0 0 1 7 (-115134239152676) true = box27919_12_gram1_right := by decide +kernel

theorem box27919_12_gram17_run : box27919_12_gram1_right.bind (run row27919Orientation.signs 0 0x0) = box27919_12_gram1_right :=
  run_from_zero row27919Orientation.signs 0 box27919_12_gram1_right

def box27919_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram1_right 0 0 3 7 (71799087205428) false).map Grid.toRows)
def box27919_12_gram17_left : Option (Grid 12) := box27919_12_gram17_leftRows.map Grid.ofRows
theorem box27919_12_gram17_left_eq : splitChild? row27919Orientation.signs box27919_12_gram1_right 0 0 3 7 (71799087205428) false = box27919_12_gram17_left := by decide +kernel

def box27919_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram1_right 0 0 3 7 (71799087205428) true).map Grid.toRows)
def box27919_12_gram17_right : Option (Grid 12) := box27919_12_gram17_rightRows.map Grid.ofRows
theorem box27919_12_gram17_right_eq : splitChild? row27919Orientation.signs box27919_12_gram1_right 0 0 3 7 (71799087205428) true = box27919_12_gram17_right := by decide +kernel

theorem box27919_12_gram18_run : box27919_12_gram17_left.bind (run row27919Orientation.signs 0 0x0) = box27919_12_gram17_left :=
  run_from_zero row27919Orientation.signs 0 box27919_12_gram17_left

def box27919_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram17_left 0 0 1 7 (-70861200318567) false).map Grid.toRows)
def box27919_12_gram18_left : Option (Grid 12) := box27919_12_gram18_leftRows.map Grid.ofRows
theorem box27919_12_gram18_left_eq : splitChild? row27919Orientation.signs box27919_12_gram17_left 0 0 1 7 (-70861200318567) false = box27919_12_gram18_left := by decide +kernel

def box27919_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram17_left 0 0 1 7 (-70861200318567) true).map Grid.toRows)
def box27919_12_gram18_right : Option (Grid 12) := box27919_12_gram18_rightRows.map Grid.ofRows
theorem box27919_12_gram18_right_eq : splitChild? row27919Orientation.signs box27919_12_gram17_left 0 0 1 7 (-70861200318567) true = box27919_12_gram18_right := by decide +kernel

theorem box27919_12_gram19_run : box27919_12_gram18_left.bind (run row27919Orientation.signs 0 0x0) = box27919_12_gram18_left :=
  run_from_zero row27919Orientation.signs 0 box27919_12_gram18_left

def box27919_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram18_left 0 0 3 7 (49193624344943) false).map Grid.toRows)
def box27919_12_gram19_left : Option (Grid 12) := box27919_12_gram19_leftRows.map Grid.ofRows
theorem box27919_12_gram19_left_eq : splitChild? row27919Orientation.signs box27919_12_gram18_left 0 0 3 7 (49193624344943) false = box27919_12_gram19_left := by decide +kernel

def box27919_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram18_left 0 0 3 7 (49193624344943) true).map Grid.toRows)
def box27919_12_gram19_right : Option (Grid 12) := box27919_12_gram19_rightRows.map Grid.ofRows
theorem box27919_12_gram19_right_eq : splitChild? row27919Orientation.signs box27919_12_gram18_left 0 0 3 7 (49193624344943) true = box27919_12_gram19_right := by decide +kernel

def box27919_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram19_left.bind (run row27919Orientation.signs 1 0x9783))).map Grid.toRows)
def box27919_12_gram20_run0 : Option (Grid 12) := box27919_12_gram20_run0Rows.map Grid.ofRows
theorem box27919_12_gram20_run0_eq : (box27919_12_gram19_left.bind (run row27919Orientation.signs 1 0x9783)) = box27919_12_gram20_run0 := by decide +kernel

theorem box27919_12_gram20_run : box27919_12_gram19_left.bind (run row27919Orientation.signs 1 0x9783) = box27919_12_gram20_run0 :=
  box27919_12_gram20_run0_eq

def box27919_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram20_run0 0 0 1 7 (-92997719735622) false).map Grid.toRows)
def box27919_12_gram20_left : Option (Grid 12) := box27919_12_gram20_leftRows.map Grid.ofRows
theorem box27919_12_gram20_left_eq : splitChild? row27919Orientation.signs box27919_12_gram20_run0 0 0 1 7 (-92997719735622) false = box27919_12_gram20_left := by decide +kernel

def box27919_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram20_run0 0 0 1 7 (-92997719735622) true).map Grid.toRows)
def box27919_12_gram20_right : Option (Grid 12) := box27919_12_gram20_rightRows.map Grid.ofRows
theorem box27919_12_gram20_right_eq : splitChild? row27919Orientation.signs box27919_12_gram20_run0 0 0 1 7 (-92997719735622) true = box27919_12_gram20_right := by decide +kernel

theorem box27919_12_gram53_run : box27919_12_gram19_right.bind (run row27919Orientation.signs 0 0x0) = box27919_12_gram19_right :=
  run_from_zero row27919Orientation.signs 0 box27919_12_gram19_right

def box27919_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram19_right 0 0 1 7 (-92997719735622) false).map Grid.toRows)
def box27919_12_gram53_left : Option (Grid 12) := box27919_12_gram53_leftRows.map Grid.ofRows
theorem box27919_12_gram53_left_eq : splitChild? row27919Orientation.signs box27919_12_gram19_right 0 0 1 7 (-92997719735622) false = box27919_12_gram53_left := by decide +kernel

def box27919_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram19_right 0 0 1 7 (-92997719735622) true).map Grid.toRows)
def box27919_12_gram53_right : Option (Grid 12) := box27919_12_gram53_rightRows.map Grid.ofRows
theorem box27919_12_gram53_right_eq : splitChild? row27919Orientation.signs box27919_12_gram19_right 0 0 1 7 (-92997719735622) true = box27919_12_gram53_right := by decide +kernel

def box27919_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram53_left.bind (run row27919Orientation.signs 11 0x502143502130321050212130978385b2547182713271))).map Grid.toRows)
def box27919_12_gram54_run0 : Option (Grid 12) := box27919_12_gram54_run0Rows.map Grid.ofRows
theorem box27919_12_gram54_run0_eq : (box27919_12_gram53_left.bind (run row27919Orientation.signs 11 0x502143502130321050212130978385b2547182713271)) = box27919_12_gram54_run0 := by decide +kernel

theorem box27919_12_gram54_run : box27919_12_gram53_left.bind (run row27919Orientation.signs 11 0x502143502130321050212130978385b2547182713271) = box27919_12_gram54_run0 :=
  box27919_12_gram54_run0_eq

def box27919_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram54_run0 0 0 3 7 (60496355775185) false).map Grid.toRows)
def box27919_12_gram54_left : Option (Grid 12) := box27919_12_gram54_leftRows.map Grid.ofRows
theorem box27919_12_gram54_left_eq : splitChild? row27919Orientation.signs box27919_12_gram54_run0 0 0 3 7 (60496355775185) false = box27919_12_gram54_left := by decide +kernel

def box27919_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram54_run0 0 0 3 7 (60496355775185) true).map Grid.toRows)
def box27919_12_gram54_right : Option (Grid 12) := box27919_12_gram54_rightRows.map Grid.ofRows
theorem box27919_12_gram54_right_eq : splitChild? row27919Orientation.signs box27919_12_gram54_run0 0 0 3 7 (60496355775185) true = box27919_12_gram54_right := by decide +kernel

def box27919_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram53_right.bind (run row27919Orientation.signs 4 0x9783854143755471))).map Grid.toRows)
def box27919_12_gram77_run0 : Option (Grid 12) := box27919_12_gram77_run0Rows.map Grid.ofRows
theorem box27919_12_gram77_run0_eq : (box27919_12_gram53_right.bind (run row27919Orientation.signs 4 0x9783854143755471)) = box27919_12_gram77_run0 := by decide +kernel

theorem box27919_12_gram77_run : box27919_12_gram53_right.bind (run row27919Orientation.signs 4 0x9783854143755471) = box27919_12_gram77_run0 :=
  box27919_12_gram77_run0_eq

def box27919_12_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram77_run0 0 0 3 7 (60496355775185) false).map Grid.toRows)
def box27919_12_gram77_left : Option (Grid 12) := box27919_12_gram77_leftRows.map Grid.ofRows
theorem box27919_12_gram77_left_eq : splitChild? row27919Orientation.signs box27919_12_gram77_run0 0 0 3 7 (60496355775185) false = box27919_12_gram77_left := by decide +kernel

def box27919_12_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram77_run0 0 0 3 7 (60496355775185) true).map Grid.toRows)
def box27919_12_gram77_right : Option (Grid 12) := box27919_12_gram77_rightRows.map Grid.ofRows
theorem box27919_12_gram77_right_eq : splitChild? row27919Orientation.signs box27919_12_gram77_run0 0 0 3 7 (60496355775185) true = box27919_12_gram77_right := by decide +kernel

theorem box27919_12_gram109_run : box27919_12_gram17_right.bind (run row27919Orientation.signs 0 0x0) = box27919_12_gram17_right :=
  run_from_zero row27919Orientation.signs 0 box27919_12_gram17_right

def box27919_12_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram17_right 0 0 1 7 (-70861200318567) false).map Grid.toRows)
def box27919_12_gram109_left : Option (Grid 12) := box27919_12_gram109_leftRows.map Grid.ofRows
theorem box27919_12_gram109_left_eq : splitChild? row27919Orientation.signs box27919_12_gram17_right 0 0 1 7 (-70861200318567) false = box27919_12_gram109_left := by decide +kernel

def box27919_12_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram17_right 0 0 1 7 (-70861200318567) true).map Grid.toRows)
def box27919_12_gram109_right : Option (Grid 12) := box27919_12_gram109_rightRows.map Grid.ofRows
theorem box27919_12_gram109_right_eq : splitChild? row27919Orientation.signs box27919_12_gram17_right 0 0 1 7 (-70861200318567) true = box27919_12_gram109_right := by decide +kernel

def box27919_12_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram109_left.bind (run row27919Orientation.signs 2 0x82713271))).map Grid.toRows)
def box27919_12_gram110_run0 : Option (Grid 12) := box27919_12_gram110_run0Rows.map Grid.ofRows
theorem box27919_12_gram110_run0_eq : (box27919_12_gram109_left.bind (run row27919Orientation.signs 2 0x82713271)) = box27919_12_gram110_run0 := by decide +kernel

theorem box27919_12_gram110_run : box27919_12_gram109_left.bind (run row27919Orientation.signs 2 0x82713271) = box27919_12_gram110_run0 :=
  box27919_12_gram110_run0_eq

def box27919_12_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram110_run0 0 0 3 7 (94404550065913) false).map Grid.toRows)
def box27919_12_gram110_left : Option (Grid 12) := box27919_12_gram110_leftRows.map Grid.ofRows
theorem box27919_12_gram110_left_eq : splitChild? row27919Orientation.signs box27919_12_gram110_run0 0 0 3 7 (94404550065913) false = box27919_12_gram110_left := by decide +kernel

def box27919_12_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram110_run0 0 0 3 7 (94404550065913) true).map Grid.toRows)
def box27919_12_gram110_right : Option (Grid 12) := box27919_12_gram110_rightRows.map Grid.ofRows
theorem box27919_12_gram110_right_eq : splitChild? row27919Orientation.signs box27919_12_gram110_run0 0 0 3 7 (94404550065913) true = box27919_12_gram110_right := by decide +kernel

theorem box27919_12_gram111_run : box27919_12_gram110_left.bind (run row27919Orientation.signs 0 0x0) = box27919_12_gram110_left :=
  run_from_zero row27919Orientation.signs 0 box27919_12_gram110_left

def box27919_12_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram110_left 0 0 1 7 (-92997719735622) false).map Grid.toRows)
def box27919_12_gram111_left : Option (Grid 12) := box27919_12_gram111_leftRows.map Grid.ofRows
theorem box27919_12_gram111_left_eq : splitChild? row27919Orientation.signs box27919_12_gram110_left 0 0 1 7 (-92997719735622) false = box27919_12_gram111_left := by decide +kernel

def box27919_12_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram110_left 0 0 1 7 (-92997719735622) true).map Grid.toRows)
def box27919_12_gram111_right : Option (Grid 12) := box27919_12_gram111_rightRows.map Grid.ofRows
theorem box27919_12_gram111_right_eq : splitChild? row27919Orientation.signs box27919_12_gram110_left 0 0 1 7 (-92997719735622) true = box27919_12_gram111_right := by decide +kernel

def box27919_12_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram111_right.bind (run row27919Orientation.signs 2 0x85415471))).map Grid.toRows)
def box27919_12_gram123_run0 : Option (Grid 12) := box27919_12_gram123_run0Rows.map Grid.ofRows
theorem box27919_12_gram123_run0_eq : (box27919_12_gram111_right.bind (run row27919Orientation.signs 2 0x85415471)) = box27919_12_gram123_run0 := by decide +kernel

theorem box27919_12_gram123_run : box27919_12_gram111_right.bind (run row27919Orientation.signs 2 0x85415471) = box27919_12_gram123_run0 :=
  box27919_12_gram123_run0_eq

def box27919_12_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram123_run0 0 0 3 7 (83101818635670) false).map Grid.toRows)
def box27919_12_gram123_left : Option (Grid 12) := box27919_12_gram123_leftRows.map Grid.ofRows
theorem box27919_12_gram123_left_eq : splitChild? row27919Orientation.signs box27919_12_gram123_run0 0 0 3 7 (83101818635670) false = box27919_12_gram123_left := by decide +kernel

def box27919_12_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram123_run0 0 0 3 7 (83101818635670) true).map Grid.toRows)
def box27919_12_gram123_right : Option (Grid 12) := box27919_12_gram123_rightRows.map Grid.ofRows
theorem box27919_12_gram123_right_eq : splitChild? row27919Orientation.signs box27919_12_gram123_run0 0 0 3 7 (83101818635670) true = box27919_12_gram123_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
