module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29512 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box29512_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29512Pattern row29512Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box29512_15_start : Option (Grid 12) := box29512_15_startRows.map Grid.ofRows
theorem box29512_15_start_eq : (some (angleStart row29512Pattern row29512Cuts (209329421742506, 209698857649439))) = box29512_15_start := by decide +kernel

def box29512_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_start.bind (run row29512Orientation.signs 8 0xa98654a3a153a0434270734071407310))).map Grid.toRows)
def box29512_15_gram0_run0 : Option (Grid 12) := box29512_15_gram0_run0Rows.map Grid.ofRows
theorem box29512_15_gram0_run0_eq : (box29512_15_start.bind (run row29512Orientation.signs 8 0xa98654a3a153a0434270734071407310)) = box29512_15_gram0_run0 := by decide +kernel

theorem box29512_15_gram0_run : box29512_15_start.bind (run row29512Orientation.signs 8 0xa98654a3a153a0434270734071407310) = box29512_15_gram0_run0 :=
  box29512_15_gram0_run0_eq

def box29512_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram0_run0 0 0 4 8 (-119787614801521) false).map Grid.toRows)
def box29512_15_gram0_left : Option (Grid 12) := box29512_15_gram0_leftRows.map Grid.ofRows
theorem box29512_15_gram0_left_eq : splitChild? row29512Orientation.signs box29512_15_gram0_run0 0 0 4 8 (-119787614801521) false = box29512_15_gram0_left := by decide +kernel

def box29512_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram0_run0 0 0 4 8 (-119787614801521) true).map Grid.toRows)
def box29512_15_gram0_right : Option (Grid 12) := box29512_15_gram0_rightRows.map Grid.ofRows
theorem box29512_15_gram0_right_eq : splitChild? row29512Orientation.signs box29512_15_gram0_run0 0 0 4 8 (-119787614801521) true = box29512_15_gram0_right := by decide +kernel

theorem box29512_15_gram1_run : box29512_15_gram0_left.bind (run row29512Orientation.signs 0 0x0) = box29512_15_gram0_left :=
  run_from_zero row29512Orientation.signs 0 box29512_15_gram0_left

def box29512_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram0_left 0 0 0 8 (121726370613165) false).map Grid.toRows)
def box29512_15_gram1_left : Option (Grid 12) := box29512_15_gram1_leftRows.map Grid.ofRows
theorem box29512_15_gram1_left_eq : splitChild? row29512Orientation.signs box29512_15_gram0_left 0 0 0 8 (121726370613165) false = box29512_15_gram1_left := by decide +kernel

def box29512_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram0_left 0 0 0 8 (121726370613165) true).map Grid.toRows)
def box29512_15_gram1_right : Option (Grid 12) := box29512_15_gram1_rightRows.map Grid.ofRows
theorem box29512_15_gram1_right_eq : splitChild? row29512Orientation.signs box29512_15_gram0_left 0 0 0 8 (121726370613165) true = box29512_15_gram1_right := by decide +kernel

theorem box29512_15_gram9_run : box29512_15_gram1_right.bind (run row29512Orientation.signs 0 0x0) = box29512_15_gram1_right :=
  run_from_zero row29512Orientation.signs 0 box29512_15_gram1_right

def box29512_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram1_right 0 0 4 8 (-164743236225480) false).map Grid.toRows)
def box29512_15_gram9_left : Option (Grid 12) := box29512_15_gram9_leftRows.map Grid.ofRows
theorem box29512_15_gram9_left_eq : splitChild? row29512Orientation.signs box29512_15_gram1_right 0 0 4 8 (-164743236225480) false = box29512_15_gram9_left := by decide +kernel

def box29512_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram1_right 0 0 4 8 (-164743236225480) true).map Grid.toRows)
def box29512_15_gram9_right : Option (Grid 12) := box29512_15_gram9_rightRows.map Grid.ofRows
theorem box29512_15_gram9_right_eq : splitChild? row29512Orientation.signs box29512_15_gram1_right 0 0 4 8 (-164743236225480) true = box29512_15_gram9_right := by decide +kernel

theorem box29512_15_gram11_run : box29512_15_gram9_right.bind (run row29512Orientation.signs 0 0x0) = box29512_15_gram9_right :=
  run_from_zero row29512Orientation.signs 0 box29512_15_gram9_right

def box29512_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram9_right 0 0 0 8 (165712614131302) false).map Grid.toRows)
def box29512_15_gram11_left : Option (Grid 12) := box29512_15_gram11_leftRows.map Grid.ofRows
theorem box29512_15_gram11_left_eq : splitChild? row29512Orientation.signs box29512_15_gram9_right 0 0 0 8 (165712614131302) false = box29512_15_gram11_left := by decide +kernel

def box29512_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram9_right 0 0 0 8 (165712614131302) true).map Grid.toRows)
def box29512_15_gram11_right : Option (Grid 12) := box29512_15_gram11_rightRows.map Grid.ofRows
theorem box29512_15_gram11_right_eq : splitChild? row29512Orientation.signs box29512_15_gram9_right 0 0 0 8 (165712614131302) true = box29512_15_gram11_right := by decide +kernel

theorem box29512_15_gram50_run : box29512_15_gram0_right.bind (run row29512Orientation.signs 0 0x0) = box29512_15_gram0_right :=
  run_from_zero row29512Orientation.signs 0 box29512_15_gram0_right

def box29512_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram0_right 0 0 0 8 (121726370613165) false).map Grid.toRows)
def box29512_15_gram50_left : Option (Grid 12) := box29512_15_gram50_leftRows.map Grid.ofRows
theorem box29512_15_gram50_left_eq : splitChild? row29512Orientation.signs box29512_15_gram0_right 0 0 0 8 (121726370613165) false = box29512_15_gram50_left := by decide +kernel

def box29512_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram0_right 0 0 0 8 (121726370613165) true).map Grid.toRows)
def box29512_15_gram50_right : Option (Grid 12) := box29512_15_gram50_rightRows.map Grid.ofRows
theorem box29512_15_gram50_right_eq : splitChild? row29512Orientation.signs box29512_15_gram0_right 0 0 0 8 (121726370613165) true = box29512_15_gram50_right := by decide +kernel

theorem box29512_15_gram58_run : box29512_15_gram50_right.bind (run row29512Orientation.signs 0 0x0) = box29512_15_gram50_right :=
  run_from_zero row29512Orientation.signs 0 box29512_15_gram50_right

def box29512_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram50_right 0 0 4 8 (-74831993377562) false).map Grid.toRows)
def box29512_15_gram58_left : Option (Grid 12) := box29512_15_gram58_leftRows.map Grid.ofRows
theorem box29512_15_gram58_left_eq : splitChild? row29512Orientation.signs box29512_15_gram50_right 0 0 4 8 (-74831993377562) false = box29512_15_gram58_left := by decide +kernel

def box29512_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram50_right 0 0 4 8 (-74831993377562) true).map Grid.toRows)
def box29512_15_gram58_right : Option (Grid 12) := box29512_15_gram58_rightRows.map Grid.ofRows
theorem box29512_15_gram58_right_eq : splitChild? row29512Orientation.signs box29512_15_gram50_right 0 0 4 8 (-74831993377562) true = box29512_15_gram58_right := by decide +kernel

theorem box29512_15_gram59_run : box29512_15_gram58_left.bind (run row29512Orientation.signs 0 0x0) = box29512_15_gram58_left :=
  run_from_zero row29512Orientation.signs 0 box29512_15_gram58_left

def box29512_15_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram58_left 0 0 0 8 (165712614131302) false).map Grid.toRows)
def box29512_15_gram59_left : Option (Grid 12) := box29512_15_gram59_leftRows.map Grid.ofRows
theorem box29512_15_gram59_left_eq : splitChild? row29512Orientation.signs box29512_15_gram58_left 0 0 0 8 (165712614131302) false = box29512_15_gram59_left := by decide +kernel

def box29512_15_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram58_left 0 0 0 8 (165712614131302) true).map Grid.toRows)
def box29512_15_gram59_right : Option (Grid 12) := box29512_15_gram59_rightRows.map Grid.ofRows
theorem box29512_15_gram59_right_eq : splitChild? row29512Orientation.signs box29512_15_gram58_left 0 0 0 8 (165712614131302) true = box29512_15_gram59_right := by decide +kernel

def box29512_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram59_right.bind (run row29512Orientation.signs 1 0x8340))).map Grid.toRows)
def box29512_15_gram75_run0 : Option (Grid 12) := box29512_15_gram75_run0Rows.map Grid.ofRows
theorem box29512_15_gram75_run0_eq : (box29512_15_gram59_right.bind (run row29512Orientation.signs 1 0x8340)) = box29512_15_gram75_run0 := by decide +kernel

theorem box29512_15_gram75_run : box29512_15_gram59_right.bind (run row29512Orientation.signs 1 0x8340) = box29512_15_gram75_run0 :=
  box29512_15_gram75_run0_eq

def box29512_15_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram75_run0 0 0 4 8 (-97309804089542) false).map Grid.toRows)
def box29512_15_gram75_left : Option (Grid 12) := box29512_15_gram75_leftRows.map Grid.ofRows
theorem box29512_15_gram75_left_eq : splitChild? row29512Orientation.signs box29512_15_gram75_run0 0 0 4 8 (-97309804089542) false = box29512_15_gram75_left := by decide +kernel

def box29512_15_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram75_run0 0 0 4 8 (-97309804089542) true).map Grid.toRows)
def box29512_15_gram75_right : Option (Grid 12) := box29512_15_gram75_rightRows.map Grid.ofRows
theorem box29512_15_gram75_right_eq : splitChild? row29512Orientation.signs box29512_15_gram75_run0 0 0 4 8 (-97309804089542) true = box29512_15_gram75_right := by decide +kernel

theorem box29512_15_gram76_run : box29512_15_gram75_left.bind (run row29512Orientation.signs 0 0x0) = box29512_15_gram75_left :=
  run_from_zero row29512Orientation.signs 0 box29512_15_gram75_left

def box29512_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram75_left 0 0 0 8 (187705735890370) false).map Grid.toRows)
def box29512_15_gram76_left : Option (Grid 12) := box29512_15_gram76_leftRows.map Grid.ofRows
theorem box29512_15_gram76_left_eq : splitChild? row29512Orientation.signs box29512_15_gram75_left 0 0 0 8 (187705735890370) false = box29512_15_gram76_left := by decide +kernel

def box29512_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram75_left 0 0 0 8 (187705735890370) true).map Grid.toRows)
def box29512_15_gram76_right : Option (Grid 12) := box29512_15_gram76_rightRows.map Grid.ofRows
theorem box29512_15_gram76_right_eq : splitChild? row29512Orientation.signs box29512_15_gram75_left 0 0 0 8 (187705735890370) true = box29512_15_gram76_right := by decide +kernel

theorem box29512_15_gram141_run : box29512_15_gram75_right.bind (run row29512Orientation.signs 0 0x0) = box29512_15_gram75_right :=
  run_from_zero row29512Orientation.signs 0 box29512_15_gram75_right

def box29512_15_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram75_right 0 0 0 8 (187705735890370) false).map Grid.toRows)
def box29512_15_gram141_left : Option (Grid 12) := box29512_15_gram141_leftRows.map Grid.ofRows
theorem box29512_15_gram141_left_eq : splitChild? row29512Orientation.signs box29512_15_gram75_right 0 0 0 8 (187705735890370) false = box29512_15_gram141_left := by decide +kernel

def box29512_15_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram75_right 0 0 0 8 (187705735890370) true).map Grid.toRows)
def box29512_15_gram141_right : Option (Grid 12) := box29512_15_gram141_rightRows.map Grid.ofRows
theorem box29512_15_gram141_right_eq : splitChild? row29512Orientation.signs box29512_15_gram75_right 0 0 0 8 (187705735890370) true = box29512_15_gram141_right := by decide +kernel

def box29512_15_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram141_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
def box29512_15_gram161_run0 : Option (Grid 12) := box29512_15_gram161_run0Rows.map Grid.ofRows
theorem box29512_15_gram161_run0_eq : (box29512_15_gram141_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_15_gram161_run0 := by decide +kernel

theorem box29512_15_gram161_run : box29512_15_gram141_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_15_gram161_run0 :=
  box29512_15_gram161_run0_eq

def box29512_15_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram161_run0 0 0 4 8 (-86070898733552) false).map Grid.toRows)
def box29512_15_gram161_left : Option (Grid 12) := box29512_15_gram161_leftRows.map Grid.ofRows
theorem box29512_15_gram161_left_eq : splitChild? row29512Orientation.signs box29512_15_gram161_run0 0 0 4 8 (-86070898733552) false = box29512_15_gram161_left := by decide +kernel

def box29512_15_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram161_run0 0 0 4 8 (-86070898733552) true).map Grid.toRows)
def box29512_15_gram161_right : Option (Grid 12) := box29512_15_gram161_rightRows.map Grid.ofRows
theorem box29512_15_gram161_right_eq : splitChild? row29512Orientation.signs box29512_15_gram161_run0 0 0 4 8 (-86070898733552) true = box29512_15_gram161_right := by decide +kernel

def box29512_15_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram58_right.bind (run row29512Orientation.signs 1 0x64a8))).map Grid.toRows)
def box29512_15_gram204_run0 : Option (Grid 12) := box29512_15_gram204_run0Rows.map Grid.ofRows
theorem box29512_15_gram204_run0_eq : (box29512_15_gram58_right.bind (run row29512Orientation.signs 1 0x64a8)) = box29512_15_gram204_run0 := by decide +kernel

theorem box29512_15_gram204_run : box29512_15_gram58_right.bind (run row29512Orientation.signs 1 0x64a8) = box29512_15_gram204_run0 :=
  box29512_15_gram204_run0_eq

def box29512_15_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram204_run0 0 0 0 8 (165712614131302) false).map Grid.toRows)
def box29512_15_gram204_left : Option (Grid 12) := box29512_15_gram204_leftRows.map Grid.ofRows
theorem box29512_15_gram204_left_eq : splitChild? row29512Orientation.signs box29512_15_gram204_run0 0 0 0 8 (165712614131302) false = box29512_15_gram204_left := by decide +kernel

def box29512_15_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram204_run0 0 0 0 8 (165712614131302) true).map Grid.toRows)
def box29512_15_gram204_right : Option (Grid 12) := box29512_15_gram204_rightRows.map Grid.ofRows
theorem box29512_15_gram204_right_eq : splitChild? row29512Orientation.signs box29512_15_gram204_run0 0 0 0 8 (165712614131302) true = box29512_15_gram204_right := by decide +kernel

def box29512_15_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram204_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
def box29512_15_gram210_run0 : Option (Grid 12) := box29512_15_gram210_run0Rows.map Grid.ofRows
theorem box29512_15_gram210_run0_eq : (box29512_15_gram204_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_15_gram210_run0 := by decide +kernel

theorem box29512_15_gram210_run : box29512_15_gram204_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_15_gram210_run0 :=
  box29512_15_gram210_run0_eq

def box29512_15_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram210_run0 0 0 4 8 (-52354182665582) false).map Grid.toRows)
def box29512_15_gram210_left : Option (Grid 12) := box29512_15_gram210_leftRows.map Grid.ofRows
theorem box29512_15_gram210_left_eq : splitChild? row29512Orientation.signs box29512_15_gram210_run0 0 0 4 8 (-52354182665582) false = box29512_15_gram210_left := by decide +kernel

def box29512_15_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram210_run0 0 0 4 8 (-52354182665582) true).map Grid.toRows)
def box29512_15_gram210_right : Option (Grid 12) := box29512_15_gram210_rightRows.map Grid.ofRows
theorem box29512_15_gram210_right_eq : splitChild? row29512Orientation.signs box29512_15_gram210_run0 0 0 4 8 (-52354182665582) true = box29512_15_gram210_right := by decide +kernel

theorem box29512_15_gram211_run : box29512_15_gram210_left.bind (run row29512Orientation.signs 0 0x0) = box29512_15_gram210_left :=
  run_from_zero row29512Orientation.signs 0 box29512_15_gram210_left

def box29512_15_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram210_left 0 0 0 8 (187705735890370) false).map Grid.toRows)
def box29512_15_gram211_left : Option (Grid 12) := box29512_15_gram211_leftRows.map Grid.ofRows
theorem box29512_15_gram211_left_eq : splitChild? row29512Orientation.signs box29512_15_gram210_left 0 0 0 8 (187705735890370) false = box29512_15_gram211_left := by decide +kernel

def box29512_15_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram210_left 0 0 0 8 (187705735890370) true).map Grid.toRows)
def box29512_15_gram211_right : Option (Grid 12) := box29512_15_gram211_rightRows.map Grid.ofRows
theorem box29512_15_gram211_right_eq : splitChild? row29512Orientation.signs box29512_15_gram210_left 0 0 0 8 (187705735890370) true = box29512_15_gram211_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
