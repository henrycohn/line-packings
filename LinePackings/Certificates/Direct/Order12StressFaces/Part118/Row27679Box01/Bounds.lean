module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27679 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27679_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27679Pattern row27679Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
def box27679_1_start : Option (Grid 12) := box27679_1_startRows.map Grid.ofRows
theorem box27679_1_start_eq : (some (angleStart row27679Pattern row27679Cuts (204157319045446, 204526754952379))) = box27679_1_start := by decide +kernel

def box27679_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_start.bind (run row27679Orientation.signs 8 0x3210b184756371638531439021303210))).map Grid.toRows)
def box27679_1_gram0_run0 : Option (Grid 12) := box27679_1_gram0_run0Rows.map Grid.ofRows
theorem box27679_1_gram0_run0_eq : (box27679_1_start.bind (run row27679Orientation.signs 8 0x3210b184756371638531439021303210)) = box27679_1_gram0_run0 := by decide +kernel

theorem box27679_1_gram0_run : box27679_1_start.bind (run row27679Orientation.signs 8 0x3210b184756371638531439021303210) = box27679_1_gram0_run0 :=
  box27679_1_gram0_run0_eq

def box27679_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram0_run0 0 0 1 7 (-101807177052908) false).map Grid.toRows)
def box27679_1_gram0_left : Option (Grid 12) := box27679_1_gram0_leftRows.map Grid.ofRows
theorem box27679_1_gram0_left_eq : splitChild? row27679Orientation.signs box27679_1_gram0_run0 0 0 1 7 (-101807177052908) false = box27679_1_gram0_left := by decide +kernel

def box27679_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram0_run0 0 0 1 7 (-101807177052908) true).map Grid.toRows)
def box27679_1_gram0_right : Option (Grid 12) := box27679_1_gram0_rightRows.map Grid.ofRows
theorem box27679_1_gram0_right_eq : splitChild? row27679Orientation.signs box27679_1_gram0_run0 0 0 1 7 (-101807177052908) true = box27679_1_gram0_right := by decide +kernel

def box27679_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram0_left.bind (run row27679Orientation.signs 2 0x91748271))).map Grid.toRows)
def box27679_1_gram1_run0 : Option (Grid 12) := box27679_1_gram1_run0Rows.map Grid.ofRows
theorem box27679_1_gram1_run0_eq : (box27679_1_gram0_left.bind (run row27679Orientation.signs 2 0x91748271)) = box27679_1_gram1_run0 := by decide +kernel

theorem box27679_1_gram1_run : box27679_1_gram0_left.bind (run row27679Orientation.signs 2 0x91748271) = box27679_1_gram1_run0 :=
  box27679_1_gram1_run0_eq

def box27679_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram1_run0 0 0 3 4 (123017388743602) false).map Grid.toRows)
def box27679_1_gram1_left : Option (Grid 12) := box27679_1_gram1_leftRows.map Grid.ofRows
theorem box27679_1_gram1_left_eq : splitChild? row27679Orientation.signs box27679_1_gram1_run0 0 0 3 4 (123017388743602) false = box27679_1_gram1_left := by decide +kernel

def box27679_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram1_run0 0 0 3 4 (123017388743602) true).map Grid.toRows)
def box27679_1_gram1_right : Option (Grid 12) := box27679_1_gram1_rightRows.map Grid.ofRows
theorem box27679_1_gram1_right_eq : splitChild? row27679Orientation.signs box27679_1_gram1_run0 0 0 3 4 (123017388743602) true = box27679_1_gram1_right := by decide +kernel

def box27679_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram1_right.bind (run row27679Orientation.signs 2 0xb3847341))).map Grid.toRows)
def box27679_1_gram11_run0 : Option (Grid 12) := box27679_1_gram11_run0Rows.map Grid.ofRows
theorem box27679_1_gram11_run0_eq : (box27679_1_gram1_right.bind (run row27679Orientation.signs 2 0xb3847341)) = box27679_1_gram11_run0 := by decide +kernel

theorem box27679_1_gram11_run : box27679_1_gram1_right.bind (run row27679Orientation.signs 2 0xb3847341) = box27679_1_gram11_run0 :=
  box27679_1_gram11_run0_eq

def box27679_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram11_run0 0 0 1 7 (-145370398464542) false).map Grid.toRows)
def box27679_1_gram11_left : Option (Grid 12) := box27679_1_gram11_leftRows.map Grid.ofRows
theorem box27679_1_gram11_left_eq : splitChild? row27679Orientation.signs box27679_1_gram11_run0 0 0 1 7 (-145370398464542) false = box27679_1_gram11_left := by decide +kernel

def box27679_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram11_run0 0 0 1 7 (-145370398464542) true).map Grid.toRows)
def box27679_1_gram11_right : Option (Grid 12) := box27679_1_gram11_rightRows.map Grid.ofRows
theorem box27679_1_gram11_right_eq : splitChild? row27679Orientation.signs box27679_1_gram11_run0 0 0 1 7 (-145370398464542) true = box27679_1_gram11_right := by decide +kernel

theorem box27679_1_gram13_run : box27679_1_gram11_right.bind (run row27679Orientation.signs 0 0x0) = box27679_1_gram11_right :=
  run_from_zero row27679Orientation.signs 0 box27679_1_gram11_right

def box27679_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram11_right 0 0 3 4 (163772071847990) false).map Grid.toRows)
def box27679_1_gram13_left : Option (Grid 12) := box27679_1_gram13_leftRows.map Grid.ofRows
theorem box27679_1_gram13_left_eq : splitChild? row27679Orientation.signs box27679_1_gram11_right 0 0 3 4 (163772071847990) false = box27679_1_gram13_left := by decide +kernel

def box27679_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram11_right 0 0 3 4 (163772071847990) true).map Grid.toRows)
def box27679_1_gram13_right : Option (Grid 12) := box27679_1_gram13_rightRows.map Grid.ofRows
theorem box27679_1_gram13_right_eq : splitChild? row27679Orientation.signs box27679_1_gram11_right 0 0 3 4 (163772071847990) true = box27679_1_gram13_right := by decide +kernel

theorem box27679_1_gram44_run : box27679_1_gram0_right.bind (run row27679Orientation.signs 0 0x0) = box27679_1_gram0_right :=
  run_from_zero row27679Orientation.signs 0 box27679_1_gram0_right

def box27679_1_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram0_right 0 0 3 4 (123017388743602) false).map Grid.toRows)
def box27679_1_gram44_left : Option (Grid 12) := box27679_1_gram44_leftRows.map Grid.ofRows
theorem box27679_1_gram44_left_eq : splitChild? row27679Orientation.signs box27679_1_gram0_right 0 0 3 4 (123017388743602) false = box27679_1_gram44_left := by decide +kernel

def box27679_1_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram0_right 0 0 3 4 (123017388743602) true).map Grid.toRows)
def box27679_1_gram44_right : Option (Grid 12) := box27679_1_gram44_rightRows.map Grid.ofRows
theorem box27679_1_gram44_right_eq : splitChild? row27679Orientation.signs box27679_1_gram0_right 0 0 3 4 (123017388743602) true = box27679_1_gram44_right := by decide +kernel

def box27679_1_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram44_right.bind (run row27679Orientation.signs 2 0x9140b384))).map Grid.toRows)
def box27679_1_gram62_run0 : Option (Grid 12) := box27679_1_gram62_run0Rows.map Grid.ofRows
theorem box27679_1_gram62_run0_eq : (box27679_1_gram44_right.bind (run row27679Orientation.signs 2 0x9140b384)) = box27679_1_gram62_run0 := by decide +kernel

theorem box27679_1_gram62_run : box27679_1_gram44_right.bind (run row27679Orientation.signs 2 0x9140b384) = box27679_1_gram62_run0 :=
  box27679_1_gram62_run0_eq

def box27679_1_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram62_run0 0 0 1 7 (-58243955641274) false).map Grid.toRows)
def box27679_1_gram62_left : Option (Grid 12) := box27679_1_gram62_leftRows.map Grid.ofRows
theorem box27679_1_gram62_left_eq : splitChild? row27679Orientation.signs box27679_1_gram62_run0 0 0 1 7 (-58243955641274) false = box27679_1_gram62_left := by decide +kernel

def box27679_1_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram62_run0 0 0 1 7 (-58243955641274) true).map Grid.toRows)
def box27679_1_gram62_right : Option (Grid 12) := box27679_1_gram62_rightRows.map Grid.ofRows
theorem box27679_1_gram62_right_eq : splitChild? row27679Orientation.signs box27679_1_gram62_run0 0 0 1 7 (-58243955641274) true = box27679_1_gram62_right := by decide +kernel

theorem box27679_1_gram63_run : box27679_1_gram62_left.bind (run row27679Orientation.signs 0 0x0) = box27679_1_gram62_left :=
  run_from_zero row27679Orientation.signs 0 box27679_1_gram62_left

def box27679_1_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram62_left 0 0 3 4 (163772071847990) false).map Grid.toRows)
def box27679_1_gram63_left : Option (Grid 12) := box27679_1_gram63_leftRows.map Grid.ofRows
theorem box27679_1_gram63_left_eq : splitChild? row27679Orientation.signs box27679_1_gram62_left 0 0 3 4 (163772071847990) false = box27679_1_gram63_left := by decide +kernel

def box27679_1_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram62_left 0 0 3 4 (163772071847990) true).map Grid.toRows)
def box27679_1_gram63_right : Option (Grid 12) := box27679_1_gram63_rightRows.map Grid.ofRows
theorem box27679_1_gram63_right_eq : splitChild? row27679Orientation.signs box27679_1_gram62_left 0 0 3 4 (163772071847990) true = box27679_1_gram63_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
