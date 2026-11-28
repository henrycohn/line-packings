module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27658 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27658_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27658Pattern row27658Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box27658_7_start : Option (Grid 12) := box27658_7_startRows.map Grid.ofRows
theorem box27658_7_start_eq : (some (angleStart row27658Pattern row27658Cuts (206373934487043, 206743370393976))) = box27658_7_start := by decide +kernel

def box27658_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_start.bind (run row27658Orientation.signs 7 0x502121509784b1847653a1526152))).map Grid.toRows)
def box27658_7_gram0_run0 : Option (Grid 12) := box27658_7_gram0_run0Rows.map Grid.ofRows
theorem box27658_7_gram0_run0_eq : (box27658_7_start.bind (run row27658Orientation.signs 7 0x502121509784b1847653a1526152)) = box27658_7_gram0_run0 := by decide +kernel

theorem box27658_7_gram0_run : box27658_7_start.bind (run row27658Orientation.signs 7 0x502121509784b1847653a1526152) = box27658_7_gram0_run0 :=
  box27658_7_gram0_run0_eq

def box27658_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram0_run0 0 0 1 7 (-113944985933378) false).map Grid.toRows)
def box27658_7_gram0_left : Option (Grid 12) := box27658_7_gram0_leftRows.map Grid.ofRows
theorem box27658_7_gram0_left_eq : splitChild? row27658Orientation.signs box27658_7_gram0_run0 0 0 1 7 (-113944985933378) false = box27658_7_gram0_left := by decide +kernel

def box27658_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram0_run0 0 0 1 7 (-113944985933378) true).map Grid.toRows)
def box27658_7_gram0_right : Option (Grid 12) := box27658_7_gram0_rightRows.map Grid.ofRows
theorem box27658_7_gram0_right_eq : splitChild? row27658Orientation.signs box27658_7_gram0_run0 0 0 1 7 (-113944985933378) true = box27658_7_gram0_right := by decide +kernel

def box27658_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram0_left.bind (run row27658Orientation.signs 2 0xa1759174))).map Grid.toRows)
def box27658_7_gram1_run0 : Option (Grid 12) := box27658_7_gram1_run0Rows.map Grid.ofRows
theorem box27658_7_gram1_run0_eq : (box27658_7_gram0_left.bind (run row27658Orientation.signs 2 0xa1759174)) = box27658_7_gram1_run0 := by decide +kernel

theorem box27658_7_gram1_run : box27658_7_gram0_left.bind (run row27658Orientation.signs 2 0xa1759174) = box27658_7_gram1_run0 :=
  box27658_7_gram1_run0_eq

def box27658_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram1_run0 0 0 0 7 (81430220119842) false).map Grid.toRows)
def box27658_7_gram1_left : Option (Grid 12) := box27658_7_gram1_leftRows.map Grid.ofRows
theorem box27658_7_gram1_left_eq : splitChild? row27658Orientation.signs box27658_7_gram1_run0 0 0 0 7 (81430220119842) false = box27658_7_gram1_left := by decide +kernel

def box27658_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram1_run0 0 0 0 7 (81430220119842) true).map Grid.toRows)
def box27658_7_gram1_right : Option (Grid 12) := box27658_7_gram1_rightRows.map Grid.ofRows
theorem box27658_7_gram1_right_eq : splitChild? row27658Orientation.signs box27658_7_gram1_run0 0 0 0 7 (81430220119842) true = box27658_7_gram1_right := by decide +kernel

def box27658_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram1_left.bind (run row27658Orientation.signs 13 0xb384321050212130321097402130321097419173327071307310))).map Grid.toRows)
def box27658_7_gram2_run0 : Option (Grid 12) := box27658_7_gram2_run0Rows.map Grid.ofRows
theorem box27658_7_gram2_run0_eq : (box27658_7_gram1_left.bind (run row27658Orientation.signs 13 0xb384321050212130321097402130321097419173327071307310)) = box27658_7_gram2_run0 := by decide +kernel

theorem box27658_7_gram2_run : box27658_7_gram1_left.bind (run row27658Orientation.signs 13 0xb384321050212130321097402130321097419173327071307310) = box27658_7_gram2_run0 :=
  box27658_7_gram2_run0_eq

def box27658_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram2_run0 0 0 1 7 (-144509539697794) false).map Grid.toRows)
def box27658_7_gram2_left : Option (Grid 12) := box27658_7_gram2_leftRows.map Grid.ofRows
theorem box27658_7_gram2_left_eq : splitChild? row27658Orientation.signs box27658_7_gram2_run0 0 0 1 7 (-144509539697794) false = box27658_7_gram2_left := by decide +kernel

def box27658_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram2_run0 0 0 1 7 (-144509539697794) true).map Grid.toRows)
def box27658_7_gram2_right : Option (Grid 12) := box27658_7_gram2_rightRows.map Grid.ofRows
theorem box27658_7_gram2_right_eq : splitChild? row27658Orientation.signs box27658_7_gram2_run0 0 0 1 7 (-144509539697794) true = box27658_7_gram2_right := by decide +kernel

def box27658_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram2_right.bind (run row27658Orientation.signs 1 0x9574))).map Grid.toRows)
def box27658_7_gram4_run0 : Option (Grid 12) := box27658_7_gram4_run0Rows.map Grid.ofRows
theorem box27658_7_gram4_run0_eq : (box27658_7_gram2_right.bind (run row27658Orientation.signs 1 0x9574)) = box27658_7_gram4_run0 := by decide +kernel

theorem box27658_7_gram4_run : box27658_7_gram2_right.bind (run row27658Orientation.signs 1 0x9574) = box27658_7_gram4_run0 :=
  box27658_7_gram4_run0_eq

def box27658_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram4_run0 0 0 0 7 (51288410796311) false).map Grid.toRows)
def box27658_7_gram4_left : Option (Grid 12) := box27658_7_gram4_leftRows.map Grid.ofRows
theorem box27658_7_gram4_left_eq : splitChild? row27658Orientation.signs box27658_7_gram4_run0 0 0 0 7 (51288410796311) false = box27658_7_gram4_left := by decide +kernel

def box27658_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram4_run0 0 0 0 7 (51288410796311) true).map Grid.toRows)
def box27658_7_gram4_right : Option (Grid 12) := box27658_7_gram4_rightRows.map Grid.ofRows
theorem box27658_7_gram4_right_eq : splitChild? row27658Orientation.signs box27658_7_gram4_run0 0 0 0 7 (51288410796311) true = box27658_7_gram4_right := by decide +kernel

theorem box27658_7_gram10_run : box27658_7_gram4_right.bind (run row27658Orientation.signs 0 0x0) = box27658_7_gram4_right :=
  run_from_zero row27658Orientation.signs 0 box27658_7_gram4_right

def box27658_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram4_right 0 0 1 7 (-129227262815586) false).map Grid.toRows)
def box27658_7_gram10_left : Option (Grid 12) := box27658_7_gram10_leftRows.map Grid.ofRows
theorem box27658_7_gram10_left_eq : splitChild? row27658Orientation.signs box27658_7_gram4_right 0 0 1 7 (-129227262815586) false = box27658_7_gram10_left := by decide +kernel

def box27658_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram4_right 0 0 1 7 (-129227262815586) true).map Grid.toRows)
def box27658_7_gram10_right : Option (Grid 12) := box27658_7_gram10_rightRows.map Grid.ofRows
theorem box27658_7_gram10_right_eq : splitChild? row27658Orientation.signs box27658_7_gram4_right 0 0 1 7 (-129227262815586) true = box27658_7_gram10_right := by decide +kernel

theorem box27658_7_gram44_run : box27658_7_gram0_right.bind (run row27658Orientation.signs 0 0x0) = box27658_7_gram0_right :=
  run_from_zero row27658Orientation.signs 0 box27658_7_gram0_right

def box27658_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram0_right 0 0 0 7 (113188284582429) false).map Grid.toRows)
def box27658_7_gram44_left : Option (Grid 12) := box27658_7_gram44_leftRows.map Grid.ofRows
theorem box27658_7_gram44_left_eq : splitChild? row27658Orientation.signs box27658_7_gram0_right 0 0 0 7 (113188284582429) false = box27658_7_gram44_left := by decide +kernel

def box27658_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram0_right 0 0 0 7 (113188284582429) true).map Grid.toRows)
def box27658_7_gram44_right : Option (Grid 12) := box27658_7_gram44_rightRows.map Grid.ofRows
theorem box27658_7_gram44_right_eq : splitChild? row27658Orientation.signs box27658_7_gram0_right 0 0 0 7 (113188284582429) true = box27658_7_gram44_right := by decide +kernel

theorem box27658_7_gram45_run : box27658_7_gram44_left.bind (run row27658Orientation.signs 0 0x0) = box27658_7_gram44_left :=
  run_from_zero row27658Orientation.signs 0 box27658_7_gram44_left

def box27658_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram44_left 0 0 1 7 (-67545793703079) false).map Grid.toRows)
def box27658_7_gram45_left : Option (Grid 12) := box27658_7_gram45_leftRows.map Grid.ofRows
theorem box27658_7_gram45_left_eq : splitChild? row27658Orientation.signs box27658_7_gram44_left 0 0 1 7 (-67545793703079) false = box27658_7_gram45_left := by decide +kernel

def box27658_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram44_left 0 0 1 7 (-67545793703079) true).map Grid.toRows)
def box27658_7_gram45_right : Option (Grid 12) := box27658_7_gram45_rightRows.map Grid.ofRows
theorem box27658_7_gram45_right_eq : splitChild? row27658Orientation.signs box27658_7_gram44_left 0 0 1 7 (-67545793703079) true = box27658_7_gram45_right := by decide +kernel

theorem box27658_7_gram46_run : box27658_7_gram45_left.bind (run row27658Orientation.signs 0 0x0) = box27658_7_gram45_left :=
  run_from_zero row27658Orientation.signs 0 box27658_7_gram45_left

def box27658_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram45_left 0 0 0 7 (67167443027604) false).map Grid.toRows)
def box27658_7_gram46_left : Option (Grid 12) := box27658_7_gram46_leftRows.map Grid.ofRows
theorem box27658_7_gram46_left_eq : splitChild? row27658Orientation.signs box27658_7_gram45_left 0 0 0 7 (67167443027604) false = box27658_7_gram46_left := by decide +kernel

def box27658_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram45_left 0 0 0 7 (67167443027604) true).map Grid.toRows)
def box27658_7_gram46_right : Option (Grid 12) := box27658_7_gram46_rightRows.map Grid.ofRows
theorem box27658_7_gram46_right_eq : splitChild? row27658Orientation.signs box27658_7_gram45_left 0 0 0 7 (67167443027604) true = box27658_7_gram46_right := by decide +kernel

theorem box27658_7_gram52_run : box27658_7_gram46_right.bind (run row27658Orientation.signs 0 0x0) = box27658_7_gram46_right :=
  run_from_zero row27658Orientation.signs 0 box27658_7_gram46_right

def box27658_7_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram46_right 0 0 1 7 (-90745389818229) false).map Grid.toRows)
def box27658_7_gram52_left : Option (Grid 12) := box27658_7_gram52_leftRows.map Grid.ofRows
theorem box27658_7_gram52_left_eq : splitChild? row27658Orientation.signs box27658_7_gram46_right 0 0 1 7 (-90745389818229) false = box27658_7_gram52_left := by decide +kernel

def box27658_7_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram46_right 0 0 1 7 (-90745389818229) true).map Grid.toRows)
def box27658_7_gram52_right : Option (Grid 12) := box27658_7_gram52_rightRows.map Grid.ofRows
theorem box27658_7_gram52_right_eq : splitChild? row27658Orientation.signs box27658_7_gram46_right 0 0 1 7 (-90745389818229) true = box27658_7_gram52_right := by decide +kernel

def box27658_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram52_left.bind (run row27658Orientation.signs 3 0x854154718071))).map Grid.toRows)
def box27658_7_gram53_run0 : Option (Grid 12) := box27658_7_gram53_run0Rows.map Grid.ofRows
theorem box27658_7_gram53_run0_eq : (box27658_7_gram52_left.bind (run row27658Orientation.signs 3 0x854154718071)) = box27658_7_gram53_run0 := by decide +kernel

theorem box27658_7_gram53_run : box27658_7_gram52_left.bind (run row27658Orientation.signs 3 0x854154718071) = box27658_7_gram53_run0 :=
  box27658_7_gram53_run0_eq

def box27658_7_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram53_run0 0 0 0 7 (90177863805016) false).map Grid.toRows)
def box27658_7_gram53_left : Option (Grid 12) := box27658_7_gram53_leftRows.map Grid.ofRows
theorem box27658_7_gram53_left_eq : splitChild? row27658Orientation.signs box27658_7_gram53_run0 0 0 0 7 (90177863805016) false = box27658_7_gram53_left := by decide +kernel

def box27658_7_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram53_run0 0 0 0 7 (90177863805016) true).map Grid.toRows)
def box27658_7_gram53_right : Option (Grid 12) := box27658_7_gram53_rightRows.map Grid.ofRows
theorem box27658_7_gram53_right_eq : splitChild? row27658Orientation.signs box27658_7_gram53_run0 0 0 0 7 (90177863805016) true = box27658_7_gram53_right := by decide +kernel

def box27658_7_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram52_right.bind (run row27658Orientation.signs 3 0x854195745471))).map Grid.toRows)
def box27658_7_gram96_run0 : Option (Grid 12) := box27658_7_gram96_run0Rows.map Grid.ofRows
theorem box27658_7_gram96_run0_eq : (box27658_7_gram52_right.bind (run row27658Orientation.signs 3 0x854195745471)) = box27658_7_gram96_run0 := by decide +kernel

theorem box27658_7_gram96_run : box27658_7_gram52_right.bind (run row27658Orientation.signs 3 0x854195745471) = box27658_7_gram96_run0 :=
  box27658_7_gram96_run0_eq

def box27658_7_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram96_run0 0 0 0 7 (90177863805016) false).map Grid.toRows)
def box27658_7_gram96_left : Option (Grid 12) := box27658_7_gram96_leftRows.map Grid.ofRows
theorem box27658_7_gram96_left_eq : splitChild? row27658Orientation.signs box27658_7_gram96_run0 0 0 0 7 (90177863805016) false = box27658_7_gram96_left := by decide +kernel

def box27658_7_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram96_run0 0 0 0 7 (90177863805016) true).map Grid.toRows)
def box27658_7_gram96_right : Option (Grid 12) := box27658_7_gram96_rightRows.map Grid.ofRows
theorem box27658_7_gram96_right_eq : splitChild? row27658Orientation.signs box27658_7_gram96_run0 0 0 0 7 (90177863805016) true = box27658_7_gram96_right := by decide +kernel

theorem box27658_7_gram130_run : box27658_7_gram44_right.bind (run row27658Orientation.signs 0 0x0) = box27658_7_gram44_right :=
  run_from_zero row27658Orientation.signs 0 box27658_7_gram44_right

def box27658_7_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram44_right 0 0 1 7 (-67545793703079) false).map Grid.toRows)
def box27658_7_gram130_left : Option (Grid 12) := box27658_7_gram130_leftRows.map Grid.ofRows
theorem box27658_7_gram130_left_eq : splitChild? row27658Orientation.signs box27658_7_gram44_right 0 0 1 7 (-67545793703079) false = box27658_7_gram130_left := by decide +kernel

def box27658_7_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram44_right 0 0 1 7 (-67545793703079) true).map Grid.toRows)
def box27658_7_gram130_right : Option (Grid 12) := box27658_7_gram130_rightRows.map Grid.ofRows
theorem box27658_7_gram130_right_eq : splitChild? row27658Orientation.signs box27658_7_gram44_right 0 0 1 7 (-67545793703079) true = box27658_7_gram130_right := by decide +kernel

theorem box27658_7_gram131_run : box27658_7_gram130_left.bind (run row27658Orientation.signs 0 0x0) = box27658_7_gram130_left :=
  run_from_zero row27658Orientation.signs 0 box27658_7_gram130_left

def box27658_7_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram130_left 0 0 0 7 (159209126137253) false).map Grid.toRows)
def box27658_7_gram131_left : Option (Grid 12) := box27658_7_gram131_leftRows.map Grid.ofRows
theorem box27658_7_gram131_left_eq : splitChild? row27658Orientation.signs box27658_7_gram130_left 0 0 0 7 (159209126137253) false = box27658_7_gram131_left := by decide +kernel

def box27658_7_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram130_left 0 0 0 7 (159209126137253) true).map Grid.toRows)
def box27658_7_gram131_right : Option (Grid 12) := box27658_7_gram131_rightRows.map Grid.ofRows
theorem box27658_7_gram131_right_eq : splitChild? row27658Orientation.signs box27658_7_gram130_left 0 0 0 7 (159209126137253) true = box27658_7_gram131_right := by decide +kernel

theorem box27658_7_gram132_run : box27658_7_gram131_left.bind (run row27658Orientation.signs 0 0x0) = box27658_7_gram131_left :=
  run_from_zero row27658Orientation.signs 0 box27658_7_gram131_left

def box27658_7_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram131_left 0 0 1 7 (-90745389818229) false).map Grid.toRows)
def box27658_7_gram132_left : Option (Grid 12) := box27658_7_gram132_leftRows.map Grid.ofRows
theorem box27658_7_gram132_left_eq : splitChild? row27658Orientation.signs box27658_7_gram131_left 0 0 1 7 (-90745389818229) false = box27658_7_gram132_left := by decide +kernel

def box27658_7_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram131_left 0 0 1 7 (-90745389818229) true).map Grid.toRows)
def box27658_7_gram132_right : Option (Grid 12) := box27658_7_gram132_rightRows.map Grid.ofRows
theorem box27658_7_gram132_right_eq : splitChild? row27658Orientation.signs box27658_7_gram131_left 0 0 1 7 (-90745389818229) true = box27658_7_gram132_right := by decide +kernel

def box27658_7_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram132_right.bind (run row27658Orientation.signs 5 0xb3848541435054715071))).map Grid.toRows)
def box27658_7_gram134_run0 : Option (Grid 12) := box27658_7_gram134_run0Rows.map Grid.ofRows
theorem box27658_7_gram134_run0_eq : (box27658_7_gram132_right.bind (run row27658Orientation.signs 5 0xb3848541435054715071)) = box27658_7_gram134_run0 := by decide +kernel

theorem box27658_7_gram134_run : box27658_7_gram132_right.bind (run row27658Orientation.signs 5 0xb3848541435054715071) = box27658_7_gram134_run0 :=
  box27658_7_gram134_run0_eq

def box27658_7_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram134_run0 0 0 0 7 (136198705359841) false).map Grid.toRows)
def box27658_7_gram134_left : Option (Grid 12) := box27658_7_gram134_leftRows.map Grid.ofRows
theorem box27658_7_gram134_left_eq : splitChild? row27658Orientation.signs box27658_7_gram134_run0 0 0 0 7 (136198705359841) false = box27658_7_gram134_left := by decide +kernel

def box27658_7_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram134_run0 0 0 0 7 (136198705359841) true).map Grid.toRows)
def box27658_7_gram134_right : Option (Grid 12) := box27658_7_gram134_rightRows.map Grid.ofRows
theorem box27658_7_gram134_right_eq : splitChild? row27658Orientation.signs box27658_7_gram134_run0 0 0 0 7 (136198705359841) true = box27658_7_gram134_right := by decide +kernel

theorem box27658_7_gram135_run : box27658_7_gram134_left.bind (run row27658Orientation.signs 0 0x0) = box27658_7_gram134_left :=
  run_from_zero row27658Orientation.signs 0 box27658_7_gram134_left

def box27658_7_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram134_left 0 0 1 7 (-79145591760654) false).map Grid.toRows)
def box27658_7_gram135_left : Option (Grid 12) := box27658_7_gram135_leftRows.map Grid.ofRows
theorem box27658_7_gram135_left_eq : splitChild? row27658Orientation.signs box27658_7_gram134_left 0 0 1 7 (-79145591760654) false = box27658_7_gram135_left := by decide +kernel

def box27658_7_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram134_left 0 0 1 7 (-79145591760654) true).map Grid.toRows)
def box27658_7_gram135_right : Option (Grid 12) := box27658_7_gram135_rightRows.map Grid.ofRows
theorem box27658_7_gram135_right_eq : splitChild? row27658Orientation.signs box27658_7_gram134_left 0 0 1 7 (-79145591760654) true = box27658_7_gram135_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
