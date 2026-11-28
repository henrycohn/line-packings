module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23860 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23860_24_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23860Pattern row23860Cuts (208221114021707, 208405831975173)))).map Grid.toRows)
def box23860_24_start : Option (Grid 12) := box23860_24_startRows.map Grid.ofRows
theorem box23860_24_start_eq : (some (angleStart row23860Pattern row23860Cuts (208221114021707, 208405831975173))) = box23860_24_start := by decide +kernel

def box23860_24_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_start.bind (run row23860Orientation.signs 2 0x21532130))).map Grid.toRows)
def box23860_24_gram0_run0 : Option (Grid 12) := box23860_24_gram0_run0Rows.map Grid.ofRows
theorem box23860_24_gram0_run0_eq : (box23860_24_start.bind (run row23860Orientation.signs 2 0x21532130)) = box23860_24_gram0_run0 := by decide +kernel

theorem box23860_24_gram0_run : box23860_24_start.bind (run row23860Orientation.signs 2 0x21532130) = box23860_24_gram0_run0 :=
  box23860_24_gram0_run0_eq

def box23860_24_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram0_run0 0 0 1 11 (114732830522940) false).map Grid.toRows)
def box23860_24_gram0_left : Option (Grid 12) := box23860_24_gram0_leftRows.map Grid.ofRows
theorem box23860_24_gram0_left_eq : splitChild? row23860Orientation.signs box23860_24_gram0_run0 0 0 1 11 (114732830522940) false = box23860_24_gram0_left := by decide +kernel

def box23860_24_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram0_run0 0 0 1 11 (114732830522940) true).map Grid.toRows)
def box23860_24_gram0_right : Option (Grid 12) := box23860_24_gram0_rightRows.map Grid.ofRows
theorem box23860_24_gram0_right_eq : splitChild? row23860Orientation.signs box23860_24_gram0_run0 0 0 1 11 (114732830522940) true = box23860_24_gram0_right := by decide +kernel

def box23860_24_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram0_left.bind (run row23860Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box23860_24_gram1_run0 : Option (Grid 12) := box23860_24_gram1_run0Rows.map Grid.ofRows
theorem box23860_24_gram1_run0_eq : (box23860_24_gram0_left.bind (run row23860Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210)) = box23860_24_gram1_run0 := by decide +kernel

theorem box23860_24_gram1_run : box23860_24_gram0_left.bind (run row23860Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210) = box23860_24_gram1_run0 :=
  box23860_24_gram1_run0_eq

def box23860_24_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram1_run0 0 0 1 11 (70660496003699) false).map Grid.toRows)
def box23860_24_gram1_left : Option (Grid 12) := box23860_24_gram1_leftRows.map Grid.ofRows
theorem box23860_24_gram1_left_eq : splitChild? row23860Orientation.signs box23860_24_gram1_run0 0 0 1 11 (70660496003699) false = box23860_24_gram1_left := by decide +kernel

def box23860_24_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram1_run0 0 0 1 11 (70660496003699) true).map Grid.toRows)
def box23860_24_gram1_right : Option (Grid 12) := box23860_24_gram1_rightRows.map Grid.ofRows
theorem box23860_24_gram1_right_eq : splitChild? row23860Orientation.signs box23860_24_gram1_run0 0 0 1 11 (70660496003699) true = box23860_24_gram1_right := by decide +kernel

theorem box23860_24_gram3_run : box23860_24_gram1_right.bind (run row23860Orientation.signs 0 0x0) = box23860_24_gram1_right :=
  run_from_zero row23860Orientation.signs 0 box23860_24_gram1_right

def box23860_24_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram1_right 0 0 0 5 (167484499685101) false).map Grid.toRows)
def box23860_24_gram3_left : Option (Grid 12) := box23860_24_gram3_leftRows.map Grid.ofRows
theorem box23860_24_gram3_left_eq : splitChild? row23860Orientation.signs box23860_24_gram1_right 0 0 0 5 (167484499685101) false = box23860_24_gram3_left := by decide +kernel

def box23860_24_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram1_right 0 0 0 5 (167484499685101) true).map Grid.toRows)
def box23860_24_gram3_right : Option (Grid 12) := box23860_24_gram3_rightRows.map Grid.ofRows
theorem box23860_24_gram3_right_eq : splitChild? row23860Orientation.signs box23860_24_gram1_right 0 0 0 5 (167484499685101) true = box23860_24_gram3_right := by decide +kernel

theorem box23860_24_gram5_run : box23860_24_gram3_right.bind (run row23860Orientation.signs 0 0x0) = box23860_24_gram3_right :=
  run_from_zero row23860Orientation.signs 0 box23860_24_gram3_right

def box23860_24_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram3_right 0 0 1 11 (92696663263319) false).map Grid.toRows)
def box23860_24_gram5_left : Option (Grid 12) := box23860_24_gram5_leftRows.map Grid.ofRows
theorem box23860_24_gram5_left_eq : splitChild? row23860Orientation.signs box23860_24_gram3_right 0 0 1 11 (92696663263319) false = box23860_24_gram5_left := by decide +kernel

def box23860_24_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram3_right 0 0 1 11 (92696663263319) true).map Grid.toRows)
def box23860_24_gram5_right : Option (Grid 12) := box23860_24_gram5_rightRows.map Grid.ofRows
theorem box23860_24_gram5_right_eq : splitChild? row23860Orientation.signs box23860_24_gram3_right 0 0 1 11 (92696663263319) true = box23860_24_gram5_right := by decide +kernel

def box23860_24_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1))).map Grid.toRows)
def box23860_24_gram6_run0 : Option (Grid 12) := box23860_24_gram6_run0Rows.map Grid.ofRows
theorem box23860_24_gram6_run0_eq : (box23860_24_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1)) = box23860_24_gram6_run0 := by decide +kernel

theorem box23860_24_gram6_run : box23860_24_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1) = box23860_24_gram6_run0 :=
  box23860_24_gram6_run0_eq

def box23860_24_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram6_run0 0 0 0 5 (187945165830137) false).map Grid.toRows)
def box23860_24_gram6_left : Option (Grid 12) := box23860_24_gram6_leftRows.map Grid.ofRows
theorem box23860_24_gram6_left_eq : splitChild? row23860Orientation.signs box23860_24_gram6_run0 0 0 0 5 (187945165830137) false = box23860_24_gram6_left := by decide +kernel

def box23860_24_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram6_run0 0 0 0 5 (187945165830137) true).map Grid.toRows)
def box23860_24_gram6_right : Option (Grid 12) := box23860_24_gram6_rightRows.map Grid.ofRows
theorem box23860_24_gram6_right_eq : splitChild? row23860Orientation.signs box23860_24_gram6_run0 0 0 0 5 (187945165830137) true = box23860_24_gram6_right := by decide +kernel

def box23860_24_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram6_left.bind (run row23860Orientation.signs 11 0xb25121303210213032102130321073854251b0512150))).map Grid.toRows)
def box23860_24_gram7_run0 : Option (Grid 12) := box23860_24_gram7_run0Rows.map Grid.ofRows
theorem box23860_24_gram7_run0_eq : (box23860_24_gram6_left.bind (run row23860Orientation.signs 11 0xb25121303210213032102130321073854251b0512150)) = box23860_24_gram7_run0 := by decide +kernel

theorem box23860_24_gram7_run : box23860_24_gram6_left.bind (run row23860Orientation.signs 11 0xb25121303210213032102130321073854251b0512150) = box23860_24_gram7_run0 :=
  box23860_24_gram7_run0_eq

def box23860_24_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram7_run0 0 0 1 11 (81678579633509) false).map Grid.toRows)
def box23860_24_gram7_left : Option (Grid 12) := box23860_24_gram7_leftRows.map Grid.ofRows
theorem box23860_24_gram7_left_eq : splitChild? row23860Orientation.signs box23860_24_gram7_run0 0 0 1 11 (81678579633509) false = box23860_24_gram7_left := by decide +kernel

def box23860_24_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram7_run0 0 0 1 11 (81678579633509) true).map Grid.toRows)
def box23860_24_gram7_right : Option (Grid 12) := box23860_24_gram7_rightRows.map Grid.ofRows
theorem box23860_24_gram7_right_eq : splitChild? row23860Orientation.signs box23860_24_gram7_run0 0 0 1 11 (81678579633509) true = box23860_24_gram7_right := by decide +kernel

def box23860_24_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram7_left.bind (run row23860Orientation.signs 12 0x324042536052703265403240431042534051432154b1b720))).map Grid.toRows)
def box23860_24_gram8_run0 : Option (Grid 12) := box23860_24_gram8_run0Rows.map Grid.ofRows
theorem box23860_24_gram8_run0_eq : (box23860_24_gram7_left.bind (run row23860Orientation.signs 12 0x324042536052703265403240431042534051432154b1b720)) = box23860_24_gram8_run0 := by decide +kernel

theorem box23860_24_gram8_run : box23860_24_gram7_left.bind (run row23860Orientation.signs 12 0x324042536052703265403240431042534051432154b1b720) = box23860_24_gram8_run0 :=
  box23860_24_gram8_run0_eq

def box23860_24_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram8_run0 0 0 0 5 (177714832757619) false).map Grid.toRows)
def box23860_24_gram8_left : Option (Grid 12) := box23860_24_gram8_leftRows.map Grid.ofRows
theorem box23860_24_gram8_left_eq : splitChild? row23860Orientation.signs box23860_24_gram8_run0 0 0 0 5 (177714832757619) false = box23860_24_gram8_left := by decide +kernel

def box23860_24_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram8_run0 0 0 0 5 (177714832757619) true).map Grid.toRows)
def box23860_24_gram8_right : Option (Grid 12) := box23860_24_gram8_rightRows.map Grid.ofRows
theorem box23860_24_gram8_right_eq : splitChild? row23860Orientation.signs box23860_24_gram8_run0 0 0 0 5 (177714832757619) true = box23860_24_gram8_right := by decide +kernel

def box23860_24_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram7_right.bind (run row23860Orientation.signs 7 0x61b56052654161b061b554b1b051))).map Grid.toRows)
def box23860_24_gram19_run0 : Option (Grid 12) := box23860_24_gram19_run0Rows.map Grid.ofRows
theorem box23860_24_gram19_run0_eq : (box23860_24_gram7_right.bind (run row23860Orientation.signs 7 0x61b56052654161b061b554b1b051)) = box23860_24_gram19_run0 := by decide +kernel

theorem box23860_24_gram19_run : box23860_24_gram7_right.bind (run row23860Orientation.signs 7 0x61b56052654161b061b554b1b051) = box23860_24_gram19_run0 :=
  box23860_24_gram19_run0_eq

def box23860_24_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram19_run0 0 0 0 5 (177714832757619) false).map Grid.toRows)
def box23860_24_gram19_left : Option (Grid 12) := box23860_24_gram19_leftRows.map Grid.ofRows
theorem box23860_24_gram19_left_eq : splitChild? row23860Orientation.signs box23860_24_gram19_run0 0 0 0 5 (177714832757619) false = box23860_24_gram19_left := by decide +kernel

def box23860_24_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram19_run0 0 0 0 5 (177714832757619) true).map Grid.toRows)
def box23860_24_gram19_right : Option (Grid 12) := box23860_24_gram19_rightRows.map Grid.ofRows
theorem box23860_24_gram19_right_eq : splitChild? row23860Orientation.signs box23860_24_gram19_run0 0 0 0 5 (177714832757619) true = box23860_24_gram19_right := by decide +kernel

theorem box23860_24_gram34_run : box23860_24_gram6_right.bind (run row23860Orientation.signs 0 0x0) = box23860_24_gram6_right :=
  run_from_zero row23860Orientation.signs 0 box23860_24_gram6_right

def box23860_24_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram6_right 0 0 1 11 (81678579633509) false).map Grid.toRows)
def box23860_24_gram34_left : Option (Grid 12) := box23860_24_gram34_leftRows.map Grid.ofRows
theorem box23860_24_gram34_left_eq : splitChild? row23860Orientation.signs box23860_24_gram6_right 0 0 1 11 (81678579633509) false = box23860_24_gram34_left := by decide +kernel

def box23860_24_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram6_right 0 0 1 11 (81678579633509) true).map Grid.toRows)
def box23860_24_gram34_right : Option (Grid 12) := box23860_24_gram34_rightRows.map Grid.ofRows
theorem box23860_24_gram34_right_eq : splitChild? row23860Orientation.signs box23860_24_gram6_right 0 0 1 11 (81678579633509) true = box23860_24_gram34_right := by decide +kernel

def box23860_24_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram34_right.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
def box23860_24_gram46_run0 : Option (Grid 12) := box23860_24_gram46_run0Rows.map Grid.ofRows
theorem box23860_24_gram46_run0_eq : (box23860_24_gram34_right.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_24_gram46_run0 := by decide +kernel

theorem box23860_24_gram46_run : box23860_24_gram34_right.bind (run row23860Orientation.signs 1 0x54b1) = box23860_24_gram46_run0 :=
  box23860_24_gram46_run0_eq

def box23860_24_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram46_run0 0 0 0 5 (198175498902655) false).map Grid.toRows)
def box23860_24_gram46_left : Option (Grid 12) := box23860_24_gram46_leftRows.map Grid.ofRows
theorem box23860_24_gram46_left_eq : splitChild? row23860Orientation.signs box23860_24_gram46_run0 0 0 0 5 (198175498902655) false = box23860_24_gram46_left := by decide +kernel

def box23860_24_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram46_run0 0 0 0 5 (198175498902655) true).map Grid.toRows)
def box23860_24_gram46_right : Option (Grid 12) := box23860_24_gram46_rightRows.map Grid.ofRows
theorem box23860_24_gram46_right_eq : splitChild? row23860Orientation.signs box23860_24_gram46_run0 0 0 0 5 (198175498902655) true = box23860_24_gram46_right := by decide +kernel

def box23860_24_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram5_right.bind (run row23860Orientation.signs 1 0x4381))).map Grid.toRows)
def box23860_24_gram61_run0 : Option (Grid 12) := box23860_24_gram61_run0Rows.map Grid.ofRows
theorem box23860_24_gram61_run0_eq : (box23860_24_gram5_right.bind (run row23860Orientation.signs 1 0x4381)) = box23860_24_gram61_run0 := by decide +kernel

theorem box23860_24_gram61_run : box23860_24_gram5_right.bind (run row23860Orientation.signs 1 0x4381) = box23860_24_gram61_run0 :=
  box23860_24_gram61_run0_eq

def box23860_24_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram61_run0 0 0 0 5 (187945165830137) false).map Grid.toRows)
def box23860_24_gram61_left : Option (Grid 12) := box23860_24_gram61_leftRows.map Grid.ofRows
theorem box23860_24_gram61_left_eq : splitChild? row23860Orientation.signs box23860_24_gram61_run0 0 0 0 5 (187945165830137) false = box23860_24_gram61_left := by decide +kernel

def box23860_24_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram61_run0 0 0 0 5 (187945165830137) true).map Grid.toRows)
def box23860_24_gram61_right : Option (Grid 12) := box23860_24_gram61_rightRows.map Grid.ofRows
theorem box23860_24_gram61_right_eq : splitChild? row23860Orientation.signs box23860_24_gram61_run0 0 0 0 5 (187945165830137) true = box23860_24_gram61_right := by decide +kernel

def box23860_24_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram61_left.bind (run row23860Orientation.signs 11 0x21306510321061b02130321061b57385b05121505310))).map Grid.toRows)
def box23860_24_gram62_run0 : Option (Grid 12) := box23860_24_gram62_run0Rows.map Grid.ofRows
theorem box23860_24_gram62_run0_eq : (box23860_24_gram61_left.bind (run row23860Orientation.signs 11 0x21306510321061b02130321061b57385b05121505310)) = box23860_24_gram62_run0 := by decide +kernel

theorem box23860_24_gram62_run : box23860_24_gram61_left.bind (run row23860Orientation.signs 11 0x21306510321061b02130321061b57385b05121505310) = box23860_24_gram62_run0 :=
  box23860_24_gram62_run0_eq

def box23860_24_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram62_run0 0 0 1 11 (103714746893129) false).map Grid.toRows)
def box23860_24_gram62_left : Option (Grid 12) := box23860_24_gram62_leftRows.map Grid.ofRows
theorem box23860_24_gram62_left_eq : splitChild? row23860Orientation.signs box23860_24_gram62_run0 0 0 1 11 (103714746893129) false = box23860_24_gram62_left := by decide +kernel

def box23860_24_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram62_run0 0 0 1 11 (103714746893129) true).map Grid.toRows)
def box23860_24_gram62_right : Option (Grid 12) := box23860_24_gram62_rightRows.map Grid.ofRows
theorem box23860_24_gram62_right_eq : splitChild? row23860Orientation.signs box23860_24_gram62_run0 0 0 1 11 (103714746893129) true = box23860_24_gram62_right := by decide +kernel

theorem box23860_24_gram79_run : box23860_24_gram61_right.bind (run row23860Orientation.signs 0 0x0) = box23860_24_gram61_right :=
  run_from_zero row23860Orientation.signs 0 box23860_24_gram61_right

def box23860_24_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram61_right 0 0 1 11 (103714746893129) false).map Grid.toRows)
def box23860_24_gram79_left : Option (Grid 12) := box23860_24_gram79_leftRows.map Grid.ofRows
theorem box23860_24_gram79_left_eq : splitChild? row23860Orientation.signs box23860_24_gram61_right 0 0 1 11 (103714746893129) false = box23860_24_gram79_left := by decide +kernel

def box23860_24_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram61_right 0 0 1 11 (103714746893129) true).map Grid.toRows)
def box23860_24_gram79_right : Option (Grid 12) := box23860_24_gram79_rightRows.map Grid.ofRows
theorem box23860_24_gram79_right_eq : splitChild? row23860Orientation.signs box23860_24_gram61_right 0 0 1 11 (103714746893129) true = box23860_24_gram79_right := by decide +kernel

def box23860_24_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram79_left.bind (run row23860Orientation.signs 2 0x61b554b1))).map Grid.toRows)
def box23860_24_gram80_run0 : Option (Grid 12) := box23860_24_gram80_run0Rows.map Grid.ofRows
theorem box23860_24_gram80_run0_eq : (box23860_24_gram79_left.bind (run row23860Orientation.signs 2 0x61b554b1)) = box23860_24_gram80_run0 := by decide +kernel

theorem box23860_24_gram80_run : box23860_24_gram79_left.bind (run row23860Orientation.signs 2 0x61b554b1) = box23860_24_gram80_run0 :=
  box23860_24_gram80_run0_eq

def box23860_24_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram80_run0 0 0 0 5 (198175498902655) false).map Grid.toRows)
def box23860_24_gram80_left : Option (Grid 12) := box23860_24_gram80_leftRows.map Grid.ofRows
theorem box23860_24_gram80_left_eq : splitChild? row23860Orientation.signs box23860_24_gram80_run0 0 0 0 5 (198175498902655) false = box23860_24_gram80_left := by decide +kernel

def box23860_24_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram80_run0 0 0 0 5 (198175498902655) true).map Grid.toRows)
def box23860_24_gram80_right : Option (Grid 12) := box23860_24_gram80_rightRows.map Grid.ofRows
theorem box23860_24_gram80_right_eq : splitChild? row23860Orientation.signs box23860_24_gram80_run0 0 0 0 5 (198175498902655) true = box23860_24_gram80_right := by decide +kernel

def box23860_24_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram0_right.bind (run row23860Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box23860_24_gram108_run0 : Option (Grid 12) := box23860_24_gram108_run0Rows.map Grid.ofRows
theorem box23860_24_gram108_run0_eq : (box23860_24_gram0_right.bind (run row23860Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210)) = box23860_24_gram108_run0 := by decide +kernel

theorem box23860_24_gram108_run : box23860_24_gram0_right.bind (run row23860Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210) = box23860_24_gram108_run0 :=
  box23860_24_gram108_run0_eq

def box23860_24_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram108_run0 0 0 1 11 (158805165042181) false).map Grid.toRows)
def box23860_24_gram108_left : Option (Grid 12) := box23860_24_gram108_leftRows.map Grid.ofRows
theorem box23860_24_gram108_left_eq : splitChild? row23860Orientation.signs box23860_24_gram108_run0 0 0 1 11 (158805165042181) false = box23860_24_gram108_left := by decide +kernel

def box23860_24_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram108_run0 0 0 1 11 (158805165042181) true).map Grid.toRows)
def box23860_24_gram108_right : Option (Grid 12) := box23860_24_gram108_rightRows.map Grid.ofRows
theorem box23860_24_gram108_right_eq : splitChild? row23860Orientation.signs box23860_24_gram108_run0 0 0 1 11 (158805165042181) true = box23860_24_gram108_right := by decide +kernel

theorem box23860_24_gram109_run : box23860_24_gram108_left.bind (run row23860Orientation.signs 0 0x0) = box23860_24_gram108_left :=
  run_from_zero row23860Orientation.signs 0 box23860_24_gram108_left

def box23860_24_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram108_left 0 0 0 5 (167484499685101) false).map Grid.toRows)
def box23860_24_gram109_left : Option (Grid 12) := box23860_24_gram109_leftRows.map Grid.ofRows
theorem box23860_24_gram109_left_eq : splitChild? row23860Orientation.signs box23860_24_gram108_left 0 0 0 5 (167484499685101) false = box23860_24_gram109_left := by decide +kernel

def box23860_24_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram108_left 0 0 0 5 (167484499685101) true).map Grid.toRows)
def box23860_24_gram109_right : Option (Grid 12) := box23860_24_gram109_rightRows.map Grid.ofRows
theorem box23860_24_gram109_right_eq : splitChild? row23860Orientation.signs box23860_24_gram108_left 0 0 0 5 (167484499685101) true = box23860_24_gram109_right := by decide +kernel

theorem box23860_24_gram111_run : box23860_24_gram109_right.bind (run row23860Orientation.signs 0 0x0) = box23860_24_gram109_right :=
  run_from_zero row23860Orientation.signs 0 box23860_24_gram109_right

def box23860_24_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram109_right 0 0 1 11 (136768997782560) false).map Grid.toRows)
def box23860_24_gram111_left : Option (Grid 12) := box23860_24_gram111_leftRows.map Grid.ofRows
theorem box23860_24_gram111_left_eq : splitChild? row23860Orientation.signs box23860_24_gram109_right 0 0 1 11 (136768997782560) false = box23860_24_gram111_left := by decide +kernel

def box23860_24_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram109_right 0 0 1 11 (136768997782560) true).map Grid.toRows)
def box23860_24_gram111_right : Option (Grid 12) := box23860_24_gram111_rightRows.map Grid.ofRows
theorem box23860_24_gram111_right_eq : splitChild? row23860Orientation.signs box23860_24_gram109_right 0 0 1 11 (136768997782560) true = box23860_24_gram111_right := by decide +kernel

def box23860_24_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram111_left.bind (run row23860Orientation.signs 3 0x61b5654054b1))).map Grid.toRows)
def box23860_24_gram112_run0 : Option (Grid 12) := box23860_24_gram112_run0Rows.map Grid.ofRows
theorem box23860_24_gram112_run0_eq : (box23860_24_gram111_left.bind (run row23860Orientation.signs 3 0x61b5654054b1)) = box23860_24_gram112_run0 := by decide +kernel

theorem box23860_24_gram112_run : box23860_24_gram111_left.bind (run row23860Orientation.signs 3 0x61b5654054b1) = box23860_24_gram112_run0 :=
  box23860_24_gram112_run0_eq

def box23860_24_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram112_run0 0 0 0 5 (187945165830137) false).map Grid.toRows)
def box23860_24_gram112_left : Option (Grid 12) := box23860_24_gram112_leftRows.map Grid.ofRows
theorem box23860_24_gram112_left_eq : splitChild? row23860Orientation.signs box23860_24_gram112_run0 0 0 0 5 (187945165830137) false = box23860_24_gram112_left := by decide +kernel

def box23860_24_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram112_run0 0 0 0 5 (187945165830137) true).map Grid.toRows)
def box23860_24_gram112_right : Option (Grid 12) := box23860_24_gram112_rightRows.map Grid.ofRows
theorem box23860_24_gram112_right_eq : splitChild? row23860Orientation.signs box23860_24_gram112_run0 0 0 0 5 (187945165830137) true = box23860_24_gram112_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
