module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23817 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23817_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23817Pattern row23817Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box23817_15_start : Option (Grid 12) := box23817_15_startRows.map Grid.ofRows
theorem box23817_15_start_eq : (some (angleStart row23817Pattern row23817Cuts (209329421742506, 209698857649439))) = box23817_15_start := by decide +kernel

def box23817_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_15_start.bind (run row23817Orientation.signs 2 0xb0628531))).map Grid.toRows)
def box23817_15_gram0_run0 : Option (Grid 12) := box23817_15_gram0_run0Rows.map Grid.ofRows
theorem box23817_15_gram0_run0_eq : (box23817_15_start.bind (run row23817Orientation.signs 2 0xb0628531)) = box23817_15_gram0_run0 := by decide +kernel

theorem box23817_15_gram0_run : box23817_15_start.bind (run row23817Orientation.signs 2 0xb0628531) = box23817_15_gram0_run0 :=
  box23817_15_gram0_run0_eq

def box23817_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram0_run0 0 0 0 7 (137725825696780) false).map Grid.toRows)
def box23817_15_gram0_left : Option (Grid 12) := box23817_15_gram0_leftRows.map Grid.ofRows
theorem box23817_15_gram0_left_eq : splitChild? row23817Orientation.signs box23817_15_gram0_run0 0 0 0 7 (137725825696780) false = box23817_15_gram0_left := by decide +kernel

def box23817_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram0_run0 0 0 0 7 (137725825696780) true).map Grid.toRows)
def box23817_15_gram0_right : Option (Grid 12) := box23817_15_gram0_rightRows.map Grid.ofRows
theorem box23817_15_gram0_right_eq : splitChild? row23817Orientation.signs box23817_15_gram0_run0 0 0 0 7 (137725825696780) true = box23817_15_gram0_right := by decide +kernel

theorem box23817_15_gram14_run : box23817_15_gram0_right.bind (run row23817Orientation.signs 0 0x0) = box23817_15_gram0_right :=
  run_from_zero row23817Orientation.signs 0 box23817_15_gram0_right

def box23817_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram0_right 0 0 0 7 (173712341673109) false).map Grid.toRows)
def box23817_15_gram14_left : Option (Grid 12) := box23817_15_gram14_leftRows.map Grid.ofRows
theorem box23817_15_gram14_left_eq : splitChild? row23817Orientation.signs box23817_15_gram0_right 0 0 0 7 (173712341673109) false = box23817_15_gram14_left := by decide +kernel

def box23817_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram0_right 0 0 0 7 (173712341673109) true).map Grid.toRows)
def box23817_15_gram14_right : Option (Grid 12) := box23817_15_gram14_rightRows.map Grid.ofRows
theorem box23817_15_gram14_right_eq : splitChild? row23817Orientation.signs box23817_15_gram0_right 0 0 0 7 (173712341673109) true = box23817_15_gram14_right := by decide +kernel

theorem box23817_15_gram15_run : box23817_15_gram14_left.bind (run row23817Orientation.signs 0 0x0) = box23817_15_gram14_left :=
  run_from_zero row23817Orientation.signs 0 box23817_15_gram14_left

def box23817_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram14_left 0 0 1 2 (89422336404581) false).map Grid.toRows)
def box23817_15_gram15_left : Option (Grid 12) := box23817_15_gram15_leftRows.map Grid.ofRows
theorem box23817_15_gram15_left_eq : splitChild? row23817Orientation.signs box23817_15_gram14_left 0 0 1 2 (89422336404581) false = box23817_15_gram15_left := by decide +kernel

def box23817_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram14_left 0 0 1 2 (89422336404581) true).map Grid.toRows)
def box23817_15_gram15_right : Option (Grid 12) := box23817_15_gram15_rightRows.map Grid.ofRows
theorem box23817_15_gram15_right_eq : splitChild? row23817Orientation.signs box23817_15_gram14_left 0 0 1 2 (89422336404581) true = box23817_15_gram15_right := by decide +kernel

def box23817_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_15_gram15_left.bind (run row23817Orientation.signs 4 0x6052502142602160))).map Grid.toRows)
def box23817_15_gram16_run0 : Option (Grid 12) := box23817_15_gram16_run0Rows.map Grid.ofRows
theorem box23817_15_gram16_run0_eq : (box23817_15_gram15_left.bind (run row23817Orientation.signs 4 0x6052502142602160)) = box23817_15_gram16_run0 := by decide +kernel

theorem box23817_15_gram16_run : box23817_15_gram15_left.bind (run row23817Orientation.signs 4 0x6052502142602160) = box23817_15_gram16_run0 :=
  box23817_15_gram16_run0_eq

def box23817_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram16_run0 0 0 0 7 (155719083684944) false).map Grid.toRows)
def box23817_15_gram16_left : Option (Grid 12) := box23817_15_gram16_leftRows.map Grid.ofRows
theorem box23817_15_gram16_left_eq : splitChild? row23817Orientation.signs box23817_15_gram16_run0 0 0 0 7 (155719083684944) false = box23817_15_gram16_left := by decide +kernel

def box23817_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram16_run0 0 0 0 7 (155719083684944) true).map Grid.toRows)
def box23817_15_gram16_right : Option (Grid 12) := box23817_15_gram16_rightRows.map Grid.ofRows
theorem box23817_15_gram16_right_eq : splitChild? row23817Orientation.signs box23817_15_gram16_run0 0 0 0 7 (155719083684944) true = box23817_15_gram16_right := by decide +kernel

def box23817_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_15_gram16_left.bind (run row23817Orientation.signs 2 0x71607620))).map Grid.toRows)
def box23817_15_gram17_run0 : Option (Grid 12) := box23817_15_gram17_run0Rows.map Grid.ofRows
theorem box23817_15_gram17_run0_eq : (box23817_15_gram16_left.bind (run row23817Orientation.signs 2 0x71607620)) = box23817_15_gram17_run0 := by decide +kernel

theorem box23817_15_gram17_run : box23817_15_gram16_left.bind (run row23817Orientation.signs 2 0x71607620) = box23817_15_gram17_run0 :=
  box23817_15_gram17_run0_eq

def box23817_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram17_run0 0 0 1 2 (76771249129889) false).map Grid.toRows)
def box23817_15_gram17_left : Option (Grid 12) := box23817_15_gram17_leftRows.map Grid.ofRows
theorem box23817_15_gram17_left_eq : splitChild? row23817Orientation.signs box23817_15_gram17_run0 0 0 1 2 (76771249129889) false = box23817_15_gram17_left := by decide +kernel

def box23817_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram17_run0 0 0 1 2 (76771249129889) true).map Grid.toRows)
def box23817_15_gram17_right : Option (Grid 12) := box23817_15_gram17_rightRows.map Grid.ofRows
theorem box23817_15_gram17_right_eq : splitChild? row23817Orientation.signs box23817_15_gram17_run0 0 0 1 2 (76771249129889) true = box23817_15_gram17_right := by decide +kernel

theorem box23817_15_gram28_run : box23817_15_gram16_right.bind (run row23817Orientation.signs 0 0x0) = box23817_15_gram16_right :=
  run_from_zero row23817Orientation.signs 0 box23817_15_gram16_right

def box23817_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram16_right 0 0 1 2 (76771249129889) false).map Grid.toRows)
def box23817_15_gram28_left : Option (Grid 12) := box23817_15_gram28_leftRows.map Grid.ofRows
theorem box23817_15_gram28_left_eq : splitChild? row23817Orientation.signs box23817_15_gram16_right 0 0 1 2 (76771249129889) false = box23817_15_gram28_left := by decide +kernel

def box23817_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram16_right 0 0 1 2 (76771249129889) true).map Grid.toRows)
def box23817_15_gram28_right : Option (Grid 12) := box23817_15_gram28_rightRows.map Grid.ofRows
theorem box23817_15_gram28_right_eq : splitChild? row23817Orientation.signs box23817_15_gram16_right 0 0 1 2 (76771249129889) true = box23817_15_gram28_right := by decide +kernel

def box23817_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_15_gram28_right.bind (run row23817Orientation.signs 6 0x546192539153615253213210))).map Grid.toRows)
def box23817_15_gram32_run0 : Option (Grid 12) := box23817_15_gram32_run0Rows.map Grid.ofRows
theorem box23817_15_gram32_run0_eq : (box23817_15_gram28_right.bind (run row23817Orientation.signs 6 0x546192539153615253213210)) = box23817_15_gram32_run0 := by decide +kernel

theorem box23817_15_gram32_run : box23817_15_gram28_right.bind (run row23817Orientation.signs 6 0x546192539153615253213210) = box23817_15_gram32_run0 :=
  box23817_15_gram32_run0_eq

def box23817_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram32_run0 0 0 0 7 (164715712679026) false).map Grid.toRows)
def box23817_15_gram32_left : Option (Grid 12) := box23817_15_gram32_leftRows.map Grid.ofRows
theorem box23817_15_gram32_left_eq : splitChild? row23817Orientation.signs box23817_15_gram32_run0 0 0 0 7 (164715712679026) false = box23817_15_gram32_left := by decide +kernel

def box23817_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram32_run0 0 0 0 7 (164715712679026) true).map Grid.toRows)
def box23817_15_gram32_right : Option (Grid 12) := box23817_15_gram32_rightRows.map Grid.ofRows
theorem box23817_15_gram32_right_eq : splitChild? row23817Orientation.signs box23817_15_gram32_run0 0 0 0 7 (164715712679026) true = box23817_15_gram32_right := by decide +kernel

theorem box23817_15_gram62_run : box23817_15_gram14_right.bind (run row23817Orientation.signs 0 0x0) = box23817_15_gram14_right :=
  run_from_zero row23817Orientation.signs 0 box23817_15_gram14_right

def box23817_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram14_right 0 0 1 2 (89422336404581) false).map Grid.toRows)
def box23817_15_gram62_left : Option (Grid 12) := box23817_15_gram62_leftRows.map Grid.ofRows
theorem box23817_15_gram62_left_eq : splitChild? row23817Orientation.signs box23817_15_gram14_right 0 0 1 2 (89422336404581) false = box23817_15_gram62_left := by decide +kernel

def box23817_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram14_right 0 0 1 2 (89422336404581) true).map Grid.toRows)
def box23817_15_gram62_right : Option (Grid 12) := box23817_15_gram62_rightRows.map Grid.ofRows
theorem box23817_15_gram62_right_eq : splitChild? row23817Orientation.signs box23817_15_gram14_right 0 0 1 2 (89422336404581) true = box23817_15_gram62_right := by decide +kernel

def box23817_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_15_gram62_left.bind (run row23817Orientation.signs 9 0x216032106152605250212160605250212160))).map Grid.toRows)
def box23817_15_gram63_run0 : Option (Grid 12) := box23817_15_gram63_run0Rows.map Grid.ofRows
theorem box23817_15_gram63_run0_eq : (box23817_15_gram62_left.bind (run row23817Orientation.signs 9 0x216032106152605250212160605250212160)) = box23817_15_gram63_run0 := by decide +kernel

theorem box23817_15_gram63_run : box23817_15_gram62_left.bind (run row23817Orientation.signs 9 0x216032106152605250212160605250212160) = box23817_15_gram63_run0 :=
  box23817_15_gram63_run0_eq

def box23817_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram63_run0 0 0 0 7 (191705599661274) false).map Grid.toRows)
def box23817_15_gram63_left : Option (Grid 12) := box23817_15_gram63_leftRows.map Grid.ofRows
theorem box23817_15_gram63_left_eq : splitChild? row23817Orientation.signs box23817_15_gram63_run0 0 0 0 7 (191705599661274) false = box23817_15_gram63_left := by decide +kernel

def box23817_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram63_run0 0 0 0 7 (191705599661274) true).map Grid.toRows)
def box23817_15_gram63_right : Option (Grid 12) := box23817_15_gram63_rightRows.map Grid.ofRows
theorem box23817_15_gram63_right_eq : splitChild? row23817Orientation.signs box23817_15_gram63_run0 0 0 0 7 (191705599661274) true = box23817_15_gram63_right := by decide +kernel

theorem box23817_15_gram64_run : box23817_15_gram63_left.bind (run row23817Orientation.signs 0 0x0) = box23817_15_gram63_left :=
  run_from_zero row23817Orientation.signs 0 box23817_15_gram63_left

def box23817_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram63_left 0 0 1 2 (76771249129889) false).map Grid.toRows)
def box23817_15_gram64_left : Option (Grid 12) := box23817_15_gram64_leftRows.map Grid.ofRows
theorem box23817_15_gram64_left_eq : splitChild? row23817Orientation.signs box23817_15_gram63_left 0 0 1 2 (76771249129889) false = box23817_15_gram64_left := by decide +kernel

def box23817_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram63_left 0 0 1 2 (76771249129889) true).map Grid.toRows)
def box23817_15_gram64_right : Option (Grid 12) := box23817_15_gram64_rightRows.map Grid.ofRows
theorem box23817_15_gram64_right_eq : splitChild? row23817Orientation.signs box23817_15_gram63_left 0 0 1 2 (76771249129889) true = box23817_15_gram64_right := by decide +kernel

def box23817_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_15_gram64_right.bind (run row23817Orientation.signs 6 0xa27654619253615276217120))).map Grid.toRows)
def box23817_15_gram68_run0 : Option (Grid 12) := box23817_15_gram68_run0Rows.map Grid.ofRows
theorem box23817_15_gram68_run0_eq : (box23817_15_gram64_right.bind (run row23817Orientation.signs 6 0xa27654619253615276217120)) = box23817_15_gram68_run0 := by decide +kernel

theorem box23817_15_gram68_run : box23817_15_gram64_right.bind (run row23817Orientation.signs 6 0xa27654619253615276217120) = box23817_15_gram68_run0 :=
  box23817_15_gram68_run0_eq

def box23817_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram68_run0 0 0 0 7 (182708970667191) false).map Grid.toRows)
def box23817_15_gram68_left : Option (Grid 12) := box23817_15_gram68_leftRows.map Grid.ofRows
theorem box23817_15_gram68_left_eq : splitChild? row23817Orientation.signs box23817_15_gram68_run0 0 0 0 7 (182708970667191) false = box23817_15_gram68_left := by decide +kernel

def box23817_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram68_run0 0 0 0 7 (182708970667191) true).map Grid.toRows)
def box23817_15_gram68_right : Option (Grid 12) := box23817_15_gram68_rightRows.map Grid.ofRows
theorem box23817_15_gram68_right_eq : splitChild? row23817Orientation.signs box23817_15_gram68_run0 0 0 0 7 (182708970667191) true = box23817_15_gram68_right := by decide +kernel

def box23817_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_15_gram68_left.bind (run row23817Orientation.signs 1 0xa072))).map Grid.toRows)
def box23817_15_gram69_run0 : Option (Grid 12) := box23817_15_gram69_run0Rows.map Grid.ofRows
theorem box23817_15_gram69_run0_eq : (box23817_15_gram68_left.bind (run row23817Orientation.signs 1 0xa072)) = box23817_15_gram69_run0 := by decide +kernel

theorem box23817_15_gram69_run : box23817_15_gram68_left.bind (run row23817Orientation.signs 1 0xa072) = box23817_15_gram69_run0 :=
  box23817_15_gram69_run0_eq

def box23817_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram69_run0 0 0 1 2 (83096792767235) false).map Grid.toRows)
def box23817_15_gram69_left : Option (Grid 12) := box23817_15_gram69_leftRows.map Grid.ofRows
theorem box23817_15_gram69_left_eq : splitChild? row23817Orientation.signs box23817_15_gram69_run0 0 0 1 2 (83096792767235) false = box23817_15_gram69_left := by decide +kernel

def box23817_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram69_run0 0 0 1 2 (83096792767235) true).map Grid.toRows)
def box23817_15_gram69_right : Option (Grid 12) := box23817_15_gram69_rightRows.map Grid.ofRows
theorem box23817_15_gram69_right_eq : splitChild? row23817Orientation.signs box23817_15_gram69_run0 0 0 1 2 (83096792767235) true = box23817_15_gram69_right := by decide +kernel

theorem box23817_15_gram84_run : box23817_15_gram68_right.bind (run row23817Orientation.signs 0 0x0) = box23817_15_gram68_right :=
  run_from_zero row23817Orientation.signs 0 box23817_15_gram68_right

def box23817_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram68_right 0 0 1 2 (83096792767235) false).map Grid.toRows)
def box23817_15_gram84_left : Option (Grid 12) := box23817_15_gram84_leftRows.map Grid.ofRows
theorem box23817_15_gram84_left_eq : splitChild? row23817Orientation.signs box23817_15_gram68_right 0 0 1 2 (83096792767235) false = box23817_15_gram84_left := by decide +kernel

def box23817_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram68_right 0 0 1 2 (83096792767235) true).map Grid.toRows)
def box23817_15_gram84_right : Option (Grid 12) := box23817_15_gram84_rightRows.map Grid.ofRows
theorem box23817_15_gram84_right_eq : splitChild? row23817Orientation.signs box23817_15_gram68_right 0 0 1 2 (83096792767235) true = box23817_15_gram84_right := by decide +kernel

def box23817_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_15_gram63_right.bind (run row23817Orientation.signs 15 0x8132827181328271813282717160a0768132827176217160617576217120))).map Grid.toRows)
def box23817_15_gram99_run0 : Option (Grid 12) := box23817_15_gram99_run0Rows.map Grid.ofRows
theorem box23817_15_gram99_run0_eq : (box23817_15_gram63_right.bind (run row23817Orientation.signs 15 0x8132827181328271813282717160a0768132827176217160617576217120)) = box23817_15_gram99_run0 := by decide +kernel

theorem box23817_15_gram99_run : box23817_15_gram63_right.bind (run row23817Orientation.signs 15 0x8132827181328271813282717160a0768132827176217160617576217120) = box23817_15_gram99_run0 :=
  box23817_15_gram99_run0_eq

def box23817_15_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram99_run0 0 0 1 2 (76771249129889) false).map Grid.toRows)
def box23817_15_gram99_left : Option (Grid 12) := box23817_15_gram99_leftRows.map Grid.ofRows
theorem box23817_15_gram99_left_eq : splitChild? row23817Orientation.signs box23817_15_gram99_run0 0 0 1 2 (76771249129889) false = box23817_15_gram99_left := by decide +kernel

def box23817_15_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram99_run0 0 0 1 2 (76771249129889) true).map Grid.toRows)
def box23817_15_gram99_right : Option (Grid 12) := box23817_15_gram99_rightRows.map Grid.ofRows
theorem box23817_15_gram99_right_eq : splitChild? row23817Orientation.signs box23817_15_gram99_run0 0 0 1 2 (76771249129889) true = box23817_15_gram99_right := by decide +kernel

def box23817_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_15_gram99_right.bind (run row23817Orientation.signs 6 0x635261526052425150213210))).map Grid.toRows)
def box23817_15_gram103_run0 : Option (Grid 12) := box23817_15_gram103_run0Rows.map Grid.ofRows
theorem box23817_15_gram103_run0_eq : (box23817_15_gram99_right.bind (run row23817Orientation.signs 6 0x635261526052425150213210)) = box23817_15_gram103_run0 := by decide +kernel

theorem box23817_15_gram103_run : box23817_15_gram99_right.bind (run row23817Orientation.signs 6 0x635261526052425150213210) = box23817_15_gram103_run0 :=
  box23817_15_gram103_run0_eq

def box23817_15_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram103_run0 0 0 0 7 (200702228655356) false).map Grid.toRows)
def box23817_15_gram103_left : Option (Grid 12) := box23817_15_gram103_leftRows.map Grid.ofRows
theorem box23817_15_gram103_left_eq : splitChild? row23817Orientation.signs box23817_15_gram103_run0 0 0 0 7 (200702228655356) false = box23817_15_gram103_left := by decide +kernel

def box23817_15_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram103_run0 0 0 0 7 (200702228655356) true).map Grid.toRows)
def box23817_15_gram103_right : Option (Grid 12) := box23817_15_gram103_rightRows.map Grid.ofRows
theorem box23817_15_gram103_right_eq : splitChild? row23817Orientation.signs box23817_15_gram103_run0 0 0 0 7 (200702228655356) true = box23817_15_gram103_right := by decide +kernel

def box23817_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_15_gram103_left.bind (run row23817Orientation.signs 32 0xb263b38282714261b061406164b0a276b1328132a58182714061a64164b0b061406164b0b382a1728532b13281328271b061a690a276a076b263b382b13281328271b263b3828132827181328271a690716081328271a64176217160))).map Grid.toRows)
def box23817_15_gram104_run0 : Option (Grid 12) := box23817_15_gram104_run0Rows.map Grid.ofRows
theorem box23817_15_gram104_run0_eq : (box23817_15_gram103_left.bind (run row23817Orientation.signs 32 0xb263b38282714261b061406164b0a276b1328132a58182714061a64164b0b061406164b0b382a1728532b13281328271b061a690a276a076b263b382b13281328271b263b3828132827181328271a690716081328271a64176217160)) = box23817_15_gram104_run0 := by decide +kernel

def box23817_15_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_15_gram104_run0.bind (run row23817Orientation.signs 14 0xb263b38282714261b061406164b0a276b1328132a58182714061a641))).map Grid.toRows)
def box23817_15_gram104_run32 : Option (Grid 12) := box23817_15_gram104_run32Rows.map Grid.ofRows
theorem box23817_15_gram104_run32_eq : (box23817_15_gram104_run0.bind (run row23817Orientation.signs 14 0xb263b38282714261b061406164b0a276b1328132a58182714061a641)) = box23817_15_gram104_run32 := by decide +kernel

theorem box23817_15_gram104_run : box23817_15_gram103_left.bind (run row23817Orientation.signs 46 0xb263b38282714261b061406164b0a276b1328132a58182714061a64164b0b061406164b0b382a1728532b13281328271b061a690a276a076b263b382b13281328271b263b3828132827181328271a690716081328271a64176217160) = box23817_15_gram104_run32 :=
  run_from_eq row23817Orientation.signs 32 14 0xb263b38282714261b061406164b0a276b1328132a58182714061a64164b0b061406164b0b382a1728532b13281328271b061a690a276a076b263b382b13281328271b263b3828132827181328271a690716081328271a64176217160 box23817_15_gram104_run0_eq (box23817_15_gram104_run32_eq)

def box23817_15_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram104_run32 0 0 1 2 (83096792767235) false).map Grid.toRows)
def box23817_15_gram104_left : Option (Grid 12) := box23817_15_gram104_leftRows.map Grid.ofRows
theorem box23817_15_gram104_left_eq : splitChild? row23817Orientation.signs box23817_15_gram104_run32 0 0 1 2 (83096792767235) false = box23817_15_gram104_left := by decide +kernel

def box23817_15_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram104_run32 0 0 1 2 (83096792767235) true).map Grid.toRows)
def box23817_15_gram104_right : Option (Grid 12) := box23817_15_gram104_rightRows.map Grid.ofRows
theorem box23817_15_gram104_right_eq : splitChild? row23817Orientation.signs box23817_15_gram104_run32 0 0 1 2 (83096792767235) true = box23817_15_gram104_right := by decide +kernel

def box23817_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_15_gram62_right.bind (run row23817Orientation.signs 10 0x91602130321054616152b3212130321021303210))).map Grid.toRows)
def box23817_15_gram122_run0 : Option (Grid 12) := box23817_15_gram122_run0Rows.map Grid.ofRows
theorem box23817_15_gram122_run0_eq : (box23817_15_gram62_right.bind (run row23817Orientation.signs 10 0x91602130321054616152b3212130321021303210)) = box23817_15_gram122_run0 := by decide +kernel

theorem box23817_15_gram122_run : box23817_15_gram62_right.bind (run row23817Orientation.signs 10 0x91602130321054616152b3212130321021303210) = box23817_15_gram122_run0 :=
  box23817_15_gram122_run0_eq

def box23817_15_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram122_run0 0 0 0 7 (191705599661274) false).map Grid.toRows)
def box23817_15_gram122_left : Option (Grid 12) := box23817_15_gram122_leftRows.map Grid.ofRows
theorem box23817_15_gram122_left_eq : splitChild? row23817Orientation.signs box23817_15_gram122_run0 0 0 0 7 (191705599661274) false = box23817_15_gram122_left := by decide +kernel

def box23817_15_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram122_run0 0 0 0 7 (191705599661274) true).map Grid.toRows)
def box23817_15_gram122_right : Option (Grid 12) := box23817_15_gram122_rightRows.map Grid.ofRows
theorem box23817_15_gram122_right_eq : splitChild? row23817Orientation.signs box23817_15_gram122_run0 0 0 0 7 (191705599661274) true = box23817_15_gram122_right := by decide +kernel

theorem box23817_15_gram123_run : box23817_15_gram122_left.bind (run row23817Orientation.signs 0 0x0) = box23817_15_gram122_left :=
  run_from_zero row23817Orientation.signs 0 box23817_15_gram122_left

def box23817_15_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram122_left 0 0 1 2 (98583023166304) false).map Grid.toRows)
def box23817_15_gram123_left : Option (Grid 12) := box23817_15_gram123_leftRows.map Grid.ofRows
theorem box23817_15_gram123_left_eq : splitChild? row23817Orientation.signs box23817_15_gram122_left 0 0 1 2 (98583023166304) false = box23817_15_gram123_left := by decide +kernel

def box23817_15_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram122_left 0 0 1 2 (98583023166304) true).map Grid.toRows)
def box23817_15_gram123_right : Option (Grid 12) := box23817_15_gram123_rightRows.map Grid.ofRows
theorem box23817_15_gram123_right_eq : splitChild? row23817Orientation.signs box23817_15_gram122_left 0 0 1 2 (98583023166304) true = box23817_15_gram123_right := by decide +kernel

theorem box23817_15_gram134_run : box23817_15_gram122_right.bind (run row23817Orientation.signs 0 0x0) = box23817_15_gram122_right :=
  run_from_zero row23817Orientation.signs 0 box23817_15_gram122_right

def box23817_15_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram122_right 0 0 1 2 (98583023166304) false).map Grid.toRows)
def box23817_15_gram134_left : Option (Grid 12) := box23817_15_gram134_leftRows.map Grid.ofRows
theorem box23817_15_gram134_left_eq : splitChild? row23817Orientation.signs box23817_15_gram122_right 0 0 1 2 (98583023166304) false = box23817_15_gram134_left := by decide +kernel

def box23817_15_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram122_right 0 0 1 2 (98583023166304) true).map Grid.toRows)
def box23817_15_gram134_right : Option (Grid 12) := box23817_15_gram134_rightRows.map Grid.ofRows
theorem box23817_15_gram134_right_eq : splitChild? row23817Orientation.signs box23817_15_gram122_right 0 0 1 2 (98583023166304) true = box23817_15_gram134_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
