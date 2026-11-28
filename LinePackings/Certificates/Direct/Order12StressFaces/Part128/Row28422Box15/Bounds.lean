module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28422 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box28422_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28422Pattern row28422Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box28422_15_start : Option (Grid 12) := box28422_15_startRows.map Grid.ofRows
theorem box28422_15_start_eq : (some (angleStart row28422Pattern row28422Cuts (209329421742506, 209698857649439))) = box28422_15_start := by decide +kernel

def box28422_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_start.bind (run row28422Orientation.signs 6 0x54a3a0439043953121303210))).map Grid.toRows)
def box28422_15_gram0_run0 : Option (Grid 12) := box28422_15_gram0_run0Rows.map Grid.ofRows
theorem box28422_15_gram0_run0_eq : (box28422_15_start.bind (run row28422Orientation.signs 6 0x54a3a0439043953121303210)) = box28422_15_gram0_run0 := by decide +kernel

theorem box28422_15_gram0_run : box28422_15_start.bind (run row28422Orientation.signs 6 0x54a3a0439043953121303210) = box28422_15_gram0_run0 :=
  box28422_15_gram0_run0_eq

def box28422_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram0_run0 0 0 0 7 (119787614801520) false).map Grid.toRows)
def box28422_15_gram0_left : Option (Grid 12) := box28422_15_gram0_leftRows.map Grid.ofRows
theorem box28422_15_gram0_left_eq : splitChild? row28422Orientation.signs box28422_15_gram0_run0 0 0 0 7 (119787614801520) false = box28422_15_gram0_left := by decide +kernel

def box28422_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram0_run0 0 0 0 7 (119787614801520) true).map Grid.toRows)
def box28422_15_gram0_right : Option (Grid 12) := box28422_15_gram0_rightRows.map Grid.ofRows
theorem box28422_15_gram0_right_eq : splitChild? row28422Orientation.signs box28422_15_gram0_run0 0 0 0 7 (119787614801520) true = box28422_15_gram0_right := by decide +kernel

theorem box28422_15_gram6_run : box28422_15_gram0_right.bind (run row28422Orientation.signs 0 0x0) = box28422_15_gram0_right :=
  run_from_zero row28422Orientation.signs 0 box28422_15_gram0_right

def box28422_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram0_right 0 0 4 7 (-119787614801521) false).map Grid.toRows)
def box28422_15_gram6_left : Option (Grid 12) := box28422_15_gram6_leftRows.map Grid.ofRows
theorem box28422_15_gram6_left_eq : splitChild? row28422Orientation.signs box28422_15_gram0_right 0 0 4 7 (-119787614801521) false = box28422_15_gram6_left := by decide +kernel

def box28422_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram0_right 0 0 4 7 (-119787614801521) true).map Grid.toRows)
def box28422_15_gram6_right : Option (Grid 12) := box28422_15_gram6_rightRows.map Grid.ofRows
theorem box28422_15_gram6_right_eq : splitChild? row28422Orientation.signs box28422_15_gram0_right 0 0 4 7 (-119787614801521) true = box28422_15_gram6_right := by decide +kernel

def box28422_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram6_left.bind (run row28422Orientation.signs 1 0x97a4))).map Grid.toRows)
def box28422_15_gram7_run0 : Option (Grid 12) := box28422_15_gram7_run0Rows.map Grid.ofRows
theorem box28422_15_gram7_run0_eq : (box28422_15_gram6_left.bind (run row28422Orientation.signs 1 0x97a4)) = box28422_15_gram7_run0 := by decide +kernel

theorem box28422_15_gram7_run : box28422_15_gram6_left.bind (run row28422Orientation.signs 1 0x97a4) = box28422_15_gram7_run0 :=
  box28422_15_gram7_run0_eq

def box28422_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram7_run0 0 0 0 7 (164743236225479) false).map Grid.toRows)
def box28422_15_gram7_left : Option (Grid 12) := box28422_15_gram7_leftRows.map Grid.ofRows
theorem box28422_15_gram7_left_eq : splitChild? row28422Orientation.signs box28422_15_gram7_run0 0 0 0 7 (164743236225479) false = box28422_15_gram7_left := by decide +kernel

def box28422_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram7_run0 0 0 0 7 (164743236225479) true).map Grid.toRows)
def box28422_15_gram7_right : Option (Grid 12) := box28422_15_gram7_rightRows.map Grid.ofRows
theorem box28422_15_gram7_right_eq : splitChild? row28422Orientation.signs box28422_15_gram7_run0 0 0 0 7 (164743236225479) true = box28422_15_gram7_right := by decide +kernel

theorem box28422_15_gram32_run : box28422_15_gram6_right.bind (run row28422Orientation.signs 0 0x0) = box28422_15_gram6_right :=
  run_from_zero row28422Orientation.signs 0 box28422_15_gram6_right

def box28422_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram6_right 0 0 0 7 (164743236225479) false).map Grid.toRows)
def box28422_15_gram32_left : Option (Grid 12) := box28422_15_gram32_leftRows.map Grid.ofRows
theorem box28422_15_gram32_left_eq : splitChild? row28422Orientation.signs box28422_15_gram6_right 0 0 0 7 (164743236225479) false = box28422_15_gram32_left := by decide +kernel

def box28422_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram6_right 0 0 0 7 (164743236225479) true).map Grid.toRows)
def box28422_15_gram32_right : Option (Grid 12) := box28422_15_gram32_rightRows.map Grid.ofRows
theorem box28422_15_gram32_right_eq : splitChild? row28422Orientation.signs box28422_15_gram6_right 0 0 0 7 (164743236225479) true = box28422_15_gram32_right := by decide +kernel

def box28422_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram32_right.bind (run row28422Orientation.signs 6 0x978171909781974071407120))).map Grid.toRows)
def box28422_15_gram40_run0 : Option (Grid 12) := box28422_15_gram40_run0Rows.map Grid.ofRows
theorem box28422_15_gram40_run0_eq : (box28422_15_gram32_right.bind (run row28422Orientation.signs 6 0x978171909781974071407120)) = box28422_15_gram40_run0 := by decide +kernel

theorem box28422_15_gram40_run : box28422_15_gram32_right.bind (run row28422Orientation.signs 6 0x978171909781974071407120) = box28422_15_gram40_run0 :=
  box28422_15_gram40_run0_eq

def box28422_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram40_run0 0 0 4 7 (-74831993377562) false).map Grid.toRows)
def box28422_15_gram40_left : Option (Grid 12) := box28422_15_gram40_leftRows.map Grid.ofRows
theorem box28422_15_gram40_left_eq : splitChild? row28422Orientation.signs box28422_15_gram40_run0 0 0 4 7 (-74831993377562) false = box28422_15_gram40_left := by decide +kernel

def box28422_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram40_run0 0 0 4 7 (-74831993377562) true).map Grid.toRows)
def box28422_15_gram40_right : Option (Grid 12) := box28422_15_gram40_rightRows.map Grid.ofRows
theorem box28422_15_gram40_right_eq : splitChild? row28422Orientation.signs box28422_15_gram40_run0 0 0 4 7 (-74831993377562) true = box28422_15_gram40_right := by decide +kernel

def box28422_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram40_left.bind (run row28422Orientation.signs 1 0x42a7))).map Grid.toRows)
def box28422_15_gram41_run0 : Option (Grid 12) := box28422_15_gram41_run0Rows.map Grid.ofRows
theorem box28422_15_gram41_run0_eq : (box28422_15_gram40_left.bind (run row28422Orientation.signs 1 0x42a7)) = box28422_15_gram41_run0 := by decide +kernel

theorem box28422_15_gram41_run : box28422_15_gram40_left.bind (run row28422Orientation.signs 1 0x42a7) = box28422_15_gram41_run0 :=
  box28422_15_gram41_run0_eq

def box28422_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram41_run0 0 0 0 7 (187221046937459) false).map Grid.toRows)
def box28422_15_gram41_left : Option (Grid 12) := box28422_15_gram41_leftRows.map Grid.ofRows
theorem box28422_15_gram41_left_eq : splitChild? row28422Orientation.signs box28422_15_gram41_run0 0 0 0 7 (187221046937459) false = box28422_15_gram41_left := by decide +kernel

def box28422_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram41_run0 0 0 0 7 (187221046937459) true).map Grid.toRows)
def box28422_15_gram41_right : Option (Grid 12) := box28422_15_gram41_rightRows.map Grid.ofRows
theorem box28422_15_gram41_right_eq : splitChild? row28422Orientation.signs box28422_15_gram41_run0 0 0 0 7 (187221046937459) true = box28422_15_gram41_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
