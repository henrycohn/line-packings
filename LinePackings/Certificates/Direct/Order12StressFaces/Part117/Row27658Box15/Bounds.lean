module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27658 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27658_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27658Pattern row27658Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box27658_15_start : Option (Grid 12) := box27658_15_startRows.map Grid.ofRows
theorem box27658_15_start_eq : (some (angleStart row27658Pattern row27658Cuts (209329421742506, 209698857649439))) = box27658_15_start := by decide +kernel

def box27658_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_start.bind (run row27658Orientation.signs 4 0xb1847653a1526152))).map Grid.toRows)
def box27658_15_gram0_run0 : Option (Grid 12) := box27658_15_gram0_run0Rows.map Grid.ofRows
theorem box27658_15_gram0_run0_eq : (box27658_15_start.bind (run row27658Orientation.signs 4 0xb1847653a1526152)) = box27658_15_gram0_run0 := by decide +kernel

theorem box27658_15_gram0_run : box27658_15_start.bind (run row27658Orientation.signs 4 0xb1847653a1526152) = box27658_15_gram0_run0 :=
  box27658_15_gram0_run0_eq

def box27658_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram0_run0 0 0 1 7 (-114391044435157) false).map Grid.toRows)
def box27658_15_gram0_left : Option (Grid 12) := box27658_15_gram0_leftRows.map Grid.ofRows
theorem box27658_15_gram0_left_eq : splitChild? row27658Orientation.signs box27658_15_gram0_run0 0 0 1 7 (-114391044435157) false = box27658_15_gram0_left := by decide +kernel

def box27658_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram0_run0 0 0 1 7 (-114391044435157) true).map Grid.toRows)
def box27658_15_gram0_right : Option (Grid 12) := box27658_15_gram0_rightRows.map Grid.ofRows
theorem box27658_15_gram0_right_eq : splitChild? row27658Orientation.signs box27658_15_gram0_run0 0 0 1 7 (-114391044435157) true = box27658_15_gram0_right := by decide +kernel

def box27658_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram0_left.bind (run row27658Orientation.signs 20 0x95417031732150212130321054739173713221303210732121303210213032102173827132717351))).map Grid.toRows)
def box27658_15_gram1_run0 : Option (Grid 12) := box27658_15_gram1_run0Rows.map Grid.ofRows
theorem box27658_15_gram1_run0_eq : (box27658_15_gram0_left.bind (run row27658Orientation.signs 20 0x95417031732150212130321054739173713221303210732121303210213032102173827132717351)) = box27658_15_gram1_run0 := by decide +kernel

theorem box27658_15_gram1_run : box27658_15_gram0_left.bind (run row27658Orientation.signs 20 0x95417031732150212130321054739173713221303210732121303210213032102173827132717351) = box27658_15_gram1_run0 :=
  box27658_15_gram1_run0_eq

def box27658_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram1_run0 0 0 0 7 (79750043921503) false).map Grid.toRows)
def box27658_15_gram1_left : Option (Grid 12) := box27658_15_gram1_leftRows.map Grid.ofRows
theorem box27658_15_gram1_left_eq : splitChild? row27658Orientation.signs box27658_15_gram1_run0 0 0 0 7 (79750043921503) false = box27658_15_gram1_left := by decide +kernel

def box27658_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram1_run0 0 0 0 7 (79750043921503) true).map Grid.toRows)
def box27658_15_gram1_right : Option (Grid 12) := box27658_15_gram1_rightRows.map Grid.ofRows
theorem box27658_15_gram1_right_eq : splitChild? row27658Orientation.signs box27658_15_gram1_run0 0 0 0 7 (79750043921503) true = box27658_15_gram1_right := by decide +kernel

theorem box27658_15_gram2_run : box27658_15_gram1_left.bind (run row27658Orientation.signs 0 0x0) = box27658_15_gram1_left :=
  run_from_zero row27658Orientation.signs 0 box27658_15_gram1_left

def box27658_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram1_left 0 0 0 7 (54813207937552) false).map Grid.toRows)
def box27658_15_gram2_left : Option (Grid 12) := box27658_15_gram2_leftRows.map Grid.ofRows
theorem box27658_15_gram2_left_eq : splitChild? row27658Orientation.signs box27658_15_gram1_left 0 0 0 7 (54813207937552) false = box27658_15_gram2_left := by decide +kernel

def box27658_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram1_left 0 0 0 7 (54813207937552) true).map Grid.toRows)
def box27658_15_gram2_right : Option (Grid 12) := box27658_15_gram2_rightRows.map Grid.ofRows
theorem box27658_15_gram2_right_eq : splitChild? row27658Orientation.signs box27658_15_gram1_left 0 0 0 7 (54813207937552) true = box27658_15_gram2_right := by decide +kernel

def box27658_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram2_right.bind (run row27658Orientation.signs 3 0xb38443507130))).map Grid.toRows)
def box27658_15_gram6_run0 : Option (Grid 12) := box27658_15_gram6_run0Rows.map Grid.ofRows
theorem box27658_15_gram6_run0_eq : (box27658_15_gram2_right.bind (run row27658Orientation.signs 3 0xb38443507130)) = box27658_15_gram6_run0 := by decide +kernel

theorem box27658_15_gram6_run : box27658_15_gram2_right.bind (run row27658Orientation.signs 3 0xb38443507130) = box27658_15_gram6_run0 :=
  box27658_15_gram6_run0_eq

def box27658_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram6_run0 0 0 1 7 (-127211201799548) false).map Grid.toRows)
def box27658_15_gram6_left : Option (Grid 12) := box27658_15_gram6_leftRows.map Grid.ofRows
theorem box27658_15_gram6_left_eq : splitChild? row27658Orientation.signs box27658_15_gram6_run0 0 0 1 7 (-127211201799548) false = box27658_15_gram6_left := by decide +kernel

def box27658_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram6_run0 0 0 1 7 (-127211201799548) true).map Grid.toRows)
def box27658_15_gram6_right : Option (Grid 12) := box27658_15_gram6_rightRows.map Grid.ofRows
theorem box27658_15_gram6_right_eq : splitChild? row27658Orientation.signs box27658_15_gram6_run0 0 0 1 7 (-127211201799548) true = box27658_15_gram6_right := by decide +kernel

def box27658_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram6_right.bind (run row27658Orientation.signs 2 0x54714371))).map Grid.toRows)
def box27658_15_gram12_run0 : Option (Grid 12) := box27658_15_gram12_run0Rows.map Grid.ofRows
theorem box27658_15_gram12_run0_eq : (box27658_15_gram6_right.bind (run row27658Orientation.signs 2 0x54714371)) = box27658_15_gram12_run0 := by decide +kernel

theorem box27658_15_gram12_run : box27658_15_gram6_right.bind (run row27658Orientation.signs 2 0x54714371) = box27658_15_gram12_run0 :=
  box27658_15_gram12_run0_eq

def box27658_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram12_run0 0 0 0 7 (67281625929527) false).map Grid.toRows)
def box27658_15_gram12_left : Option (Grid 12) := box27658_15_gram12_leftRows.map Grid.ofRows
theorem box27658_15_gram12_left_eq : splitChild? row27658Orientation.signs box27658_15_gram12_run0 0 0 0 7 (67281625929527) false = box27658_15_gram12_left := by decide +kernel

def box27658_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram12_run0 0 0 0 7 (67281625929527) true).map Grid.toRows)
def box27658_15_gram12_right : Option (Grid 12) := box27658_15_gram12_rightRows.map Grid.ofRows
theorem box27658_15_gram12_right_eq : splitChild? row27658Orientation.signs box27658_15_gram12_run0 0 0 0 7 (67281625929527) true = box27658_15_gram12_right := by decide +kernel

def box27658_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram12_left.bind (run row27658Orientation.signs 23 0xb0839053534143509540b38490535341403150214350954021303210403150214350213095738073507332707310))).map Grid.toRows)
def box27658_15_gram13_run0 : Option (Grid 12) := box27658_15_gram13_run0Rows.map Grid.ofRows
theorem box27658_15_gram13_run0_eq : (box27658_15_gram12_left.bind (run row27658Orientation.signs 23 0xb0839053534143509540b38490535341403150214350954021303210403150214350213095738073507332707310)) = box27658_15_gram13_run0 := by decide +kernel

theorem box27658_15_gram13_run : box27658_15_gram12_left.bind (run row27658Orientation.signs 23 0xb0839053534143509540b38490535341403150214350954021303210403150214350213095738073507332707310) = box27658_15_gram13_run0 :=
  box27658_15_gram13_run0_eq

def box27658_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram13_run0 0 0 1 7 (-120801123117353) false).map Grid.toRows)
def box27658_15_gram13_left : Option (Grid 12) := box27658_15_gram13_leftRows.map Grid.ofRows
theorem box27658_15_gram13_left_eq : splitChild? row27658Orientation.signs box27658_15_gram13_run0 0 0 1 7 (-120801123117353) false = box27658_15_gram13_left := by decide +kernel

def box27658_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram13_run0 0 0 1 7 (-120801123117353) true).map Grid.toRows)
def box27658_15_gram13_right : Option (Grid 12) := box27658_15_gram13_rightRows.map Grid.ofRows
theorem box27658_15_gram13_right_eq : splitChild? row27658Orientation.signs box27658_15_gram13_run0 0 0 1 7 (-120801123117353) true = box27658_15_gram13_right := by decide +kernel

theorem box27658_15_gram42_run : box27658_15_gram0_right.bind (run row27658Orientation.signs 0 0x0) = box27658_15_gram0_right :=
  run_from_zero row27658Orientation.signs 0 box27658_15_gram0_right

def box27658_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram0_right 0 0 0 7 (113967486704656) false).map Grid.toRows)
def box27658_15_gram42_left : Option (Grid 12) := box27658_15_gram42_leftRows.map Grid.ofRows
theorem box27658_15_gram42_left_eq : splitChild? row27658Orientation.signs box27658_15_gram0_right 0 0 0 7 (113967486704656) false = box27658_15_gram42_left := by decide +kernel

def box27658_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram0_right 0 0 0 7 (113967486704656) true).map Grid.toRows)
def box27658_15_gram42_right : Option (Grid 12) := box27658_15_gram42_rightRows.map Grid.ofRows
theorem box27658_15_gram42_right_eq : splitChild? row27658Orientation.signs box27658_15_gram0_right 0 0 0 7 (113967486704656) true = box27658_15_gram42_right := by decide +kernel

theorem box27658_15_gram43_run : box27658_15_gram42_left.bind (run row27658Orientation.signs 0 0x0) = box27658_15_gram42_left :=
  run_from_zero row27658Orientation.signs 0 box27658_15_gram42_left

def box27658_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram42_left 0 0 1 7 (-72133708194380) false).map Grid.toRows)
def box27658_15_gram43_left : Option (Grid 12) := box27658_15_gram43_leftRows.map Grid.ofRows
theorem box27658_15_gram43_left_eq : splitChild? row27658Orientation.signs box27658_15_gram42_left 0 0 1 7 (-72133708194380) false = box27658_15_gram43_left := by decide +kernel

def box27658_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram42_left 0 0 1 7 (-72133708194380) true).map Grid.toRows)
def box27658_15_gram43_right : Option (Grid 12) := box27658_15_gram43_rightRows.map Grid.ofRows
theorem box27658_15_gram43_right_eq : splitChild? row27658Orientation.signs box27658_15_gram42_left 0 0 1 7 (-72133708194380) true = box27658_15_gram43_right := by decide +kernel

theorem box27658_15_gram44_run : box27658_15_gram43_left.bind (run row27658Orientation.signs 0 0x0) = box27658_15_gram43_left :=
  run_from_zero row27658Orientation.signs 0 box27658_15_gram43_left

def box27658_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram43_left 0 0 0 7 (71921929329129) false).map Grid.toRows)
def box27658_15_gram44_left : Option (Grid 12) := box27658_15_gram44_leftRows.map Grid.ofRows
theorem box27658_15_gram44_left_eq : splitChild? row27658Orientation.signs box27658_15_gram43_left 0 0 0 7 (71921929329129) false = box27658_15_gram44_left := by decide +kernel

def box27658_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram43_left 0 0 0 7 (71921929329129) true).map Grid.toRows)
def box27658_15_gram44_right : Option (Grid 12) := box27658_15_gram44_rightRows.map Grid.ofRows
theorem box27658_15_gram44_right_eq : splitChild? row27658Orientation.signs box27658_15_gram43_left 0 0 0 7 (71921929329129) true = box27658_15_gram44_right := by decide +kernel

def box27658_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram44_left.bind (run row27658Orientation.signs 7 0x3210213032102130321021303270))).map Grid.toRows)
def box27658_15_gram45_run0 : Option (Grid 12) := box27658_15_gram45_run0Rows.map Grid.ofRows
theorem box27658_15_gram45_run0_eq : (box27658_15_gram44_left.bind (run row27658Orientation.signs 7 0x3210213032102130321021303270)) = box27658_15_gram45_run0 := by decide +kernel

theorem box27658_15_gram45_run : box27658_15_gram44_left.bind (run row27658Orientation.signs 7 0x3210213032102130321021303270) = box27658_15_gram45_run0 :=
  box27658_15_gram45_run0_eq

def box27658_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram45_run0 0 0 1 7 (-93262376314769) false).map Grid.toRows)
def box27658_15_gram45_left : Option (Grid 12) := box27658_15_gram45_leftRows.map Grid.ofRows
theorem box27658_15_gram45_left_eq : splitChild? row27658Orientation.signs box27658_15_gram45_run0 0 0 1 7 (-93262376314769) false = box27658_15_gram45_left := by decide +kernel

def box27658_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram45_run0 0 0 1 7 (-93262376314769) true).map Grid.toRows)
def box27658_15_gram45_right : Option (Grid 12) := box27658_15_gram45_rightRows.map Grid.ofRows
theorem box27658_15_gram45_right_eq : splitChild? row27658Orientation.signs box27658_15_gram45_run0 0 0 1 7 (-93262376314769) true = box27658_15_gram45_right := by decide +kernel

theorem box27658_15_gram46_run : box27658_15_gram45_left.bind (run row27658Orientation.signs 0 0x0) = box27658_15_gram45_left :=
  run_from_zero row27658Orientation.signs 0 box27658_15_gram45_left

def box27658_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram45_left 0 0 0 7 (50899150641365) false).map Grid.toRows)
def box27658_15_gram46_left : Option (Grid 12) := box27658_15_gram46_leftRows.map Grid.ofRows
theorem box27658_15_gram46_left_eq : splitChild? row27658Orientation.signs box27658_15_gram45_left 0 0 0 7 (50899150641365) false = box27658_15_gram46_left := by decide +kernel

def box27658_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram45_left 0 0 0 7 (50899150641365) true).map Grid.toRows)
def box27658_15_gram46_right : Option (Grid 12) := box27658_15_gram46_rightRows.map Grid.ofRows
theorem box27658_15_gram46_right_eq : splitChild? row27658Orientation.signs box27658_15_gram45_left 0 0 0 7 (50899150641365) true = box27658_15_gram46_right := by decide +kernel

def box27658_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram46_right.bind (run row27658Orientation.signs 1 0x8653))).map Grid.toRows)
def box27658_15_gram48_run0 : Option (Grid 12) := box27658_15_gram48_run0Rows.map Grid.ofRows
theorem box27658_15_gram48_run0_eq : (box27658_15_gram46_right.bind (run row27658Orientation.signs 1 0x8653)) = box27658_15_gram48_run0 := by decide +kernel

theorem box27658_15_gram48_run : box27658_15_gram46_right.bind (run row27658Orientation.signs 1 0x8653) = box27658_15_gram48_run0 :=
  box27658_15_gram48_run0_eq

def box27658_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram48_run0 0 0 1 7 (-103826710374963) false).map Grid.toRows)
def box27658_15_gram48_left : Option (Grid 12) := box27658_15_gram48_leftRows.map Grid.ofRows
theorem box27658_15_gram48_left_eq : splitChild? row27658Orientation.signs box27658_15_gram48_run0 0 0 1 7 (-103826710374963) false = box27658_15_gram48_left := by decide +kernel

def box27658_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram48_run0 0 0 1 7 (-103826710374963) true).map Grid.toRows)
def box27658_15_gram48_right : Option (Grid 12) := box27658_15_gram48_rightRows.map Grid.ofRows
theorem box27658_15_gram48_right_eq : splitChild? row27658Orientation.signs box27658_15_gram48_run0 0 0 1 7 (-103826710374963) true = box27658_15_gram48_right := by decide +kernel

theorem box27658_15_gram64_run : box27658_15_gram44_right.bind (run row27658Orientation.signs 0 0x0) = box27658_15_gram44_right :=
  run_from_zero row27658Orientation.signs 0 box27658_15_gram44_right

def box27658_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram44_right 0 0 1 7 (-93262376314769) false).map Grid.toRows)
def box27658_15_gram64_left : Option (Grid 12) := box27658_15_gram64_leftRows.map Grid.ofRows
theorem box27658_15_gram64_left_eq : splitChild? row27658Orientation.signs box27658_15_gram44_right 0 0 1 7 (-93262376314769) false = box27658_15_gram64_left := by decide +kernel

def box27658_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram44_right 0 0 1 7 (-93262376314769) true).map Grid.toRows)
def box27658_15_gram64_right : Option (Grid 12) := box27658_15_gram64_rightRows.map Grid.ofRows
theorem box27658_15_gram64_right_eq : splitChild? row27658Orientation.signs box27658_15_gram44_right 0 0 1 7 (-93262376314769) true = box27658_15_gram64_right := by decide +kernel

def box27658_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram64_left.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
def box27658_15_gram65_run0 : Option (Grid 12) := box27658_15_gram65_run0Rows.map Grid.ofRows
theorem box27658_15_gram65_run0_eq : (box27658_15_gram64_left.bind (run row27658Orientation.signs 1 0x8071)) = box27658_15_gram65_run0 := by decide +kernel

theorem box27658_15_gram65_run : box27658_15_gram64_left.bind (run row27658Orientation.signs 1 0x8071) = box27658_15_gram65_run0 :=
  box27658_15_gram65_run0_eq

def box27658_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram65_run0 0 0 0 7 (92944708016892) false).map Grid.toRows)
def box27658_15_gram65_left : Option (Grid 12) := box27658_15_gram65_leftRows.map Grid.ofRows
theorem box27658_15_gram65_left_eq : splitChild? row27658Orientation.signs box27658_15_gram65_run0 0 0 0 7 (92944708016892) false = box27658_15_gram65_left := by decide +kernel

def box27658_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram65_run0 0 0 0 7 (92944708016892) true).map Grid.toRows)
def box27658_15_gram65_right : Option (Grid 12) := box27658_15_gram65_rightRows.map Grid.ofRows
theorem box27658_15_gram65_right_eq : splitChild? row27658Orientation.signs box27658_15_gram65_run0 0 0 0 7 (92944708016892) true = box27658_15_gram65_right := by decide +kernel

theorem box27658_15_gram66_run : box27658_15_gram65_left.bind (run row27658Orientation.signs 0 0x0) = box27658_15_gram65_left :=
  run_from_zero row27658Orientation.signs 0 box27658_15_gram65_left

def box27658_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram65_left 0 0 1 7 (-103826710374963) false).map Grid.toRows)
def box27658_15_gram66_left : Option (Grid 12) := box27658_15_gram66_leftRows.map Grid.ofRows
theorem box27658_15_gram66_left_eq : splitChild? row27658Orientation.signs box27658_15_gram65_left 0 0 1 7 (-103826710374963) false = box27658_15_gram66_left := by decide +kernel

def box27658_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram65_left 0 0 1 7 (-103826710374963) true).map Grid.toRows)
def box27658_15_gram66_right : Option (Grid 12) := box27658_15_gram66_rightRows.map Grid.ofRows
theorem box27658_15_gram66_right_eq : splitChild? row27658Orientation.signs box27658_15_gram65_left 0 0 1 7 (-103826710374963) true = box27658_15_gram66_right := by decide +kernel

def box27658_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram66_left.bind (run row27658Orientation.signs 3 0x547182718071))).map Grid.toRows)
def box27658_15_gram67_run0 : Option (Grid 12) := box27658_15_gram67_run0Rows.map Grid.ofRows
theorem box27658_15_gram67_run0_eq : (box27658_15_gram66_left.bind (run row27658Orientation.signs 3 0x547182718071)) = box27658_15_gram67_run0 := by decide +kernel

theorem box27658_15_gram67_run : box27658_15_gram66_left.bind (run row27658Orientation.signs 3 0x547182718071) = box27658_15_gram67_run0 :=
  box27658_15_gram67_run0_eq

def box27658_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram67_run0 0 0 0 7 (82433318673010) false).map Grid.toRows)
def box27658_15_gram67_left : Option (Grid 12) := box27658_15_gram67_leftRows.map Grid.ofRows
theorem box27658_15_gram67_left_eq : splitChild? row27658Orientation.signs box27658_15_gram67_run0 0 0 0 7 (82433318673010) false = box27658_15_gram67_left := by decide +kernel

def box27658_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram67_run0 0 0 0 7 (82433318673010) true).map Grid.toRows)
def box27658_15_gram67_right : Option (Grid 12) := box27658_15_gram67_rightRows.map Grid.ofRows
theorem box27658_15_gram67_right_eq : splitChild? row27658Orientation.signs box27658_15_gram67_run0 0 0 0 7 (82433318673010) true = box27658_15_gram67_right := by decide +kernel

def box27658_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram66_right.bind (run row27658Orientation.signs 1 0x5471))).map Grid.toRows)
def box27658_15_gram92_run0 : Option (Grid 12) := box27658_15_gram92_run0Rows.map Grid.ofRows
theorem box27658_15_gram92_run0_eq : (box27658_15_gram66_right.bind (run row27658Orientation.signs 1 0x5471)) = box27658_15_gram92_run0 := by decide +kernel

theorem box27658_15_gram92_run : box27658_15_gram66_right.bind (run row27658Orientation.signs 1 0x5471) = box27658_15_gram92_run0 :=
  box27658_15_gram92_run0_eq

def box27658_15_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram92_run0 0 0 0 7 (82433318673010) false).map Grid.toRows)
def box27658_15_gram92_left : Option (Grid 12) := box27658_15_gram92_leftRows.map Grid.ofRows
theorem box27658_15_gram92_left_eq : splitChild? row27658Orientation.signs box27658_15_gram92_run0 0 0 0 7 (82433318673010) false = box27658_15_gram92_left := by decide +kernel

def box27658_15_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram92_run0 0 0 0 7 (82433318673010) true).map Grid.toRows)
def box27658_15_gram92_right : Option (Grid 12) := box27658_15_gram92_rightRows.map Grid.ofRows
theorem box27658_15_gram92_right_eq : splitChild? row27658Orientation.signs box27658_15_gram92_run0 0 0 0 7 (82433318673010) true = box27658_15_gram92_right := by decide +kernel

def box27658_15_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram64_right.bind (run row27658Orientation.signs 1 0x5471))).map Grid.toRows)
def box27658_15_gram136_run0 : Option (Grid 12) := box27658_15_gram136_run0Rows.map Grid.ofRows
theorem box27658_15_gram136_run0_eq : (box27658_15_gram64_right.bind (run row27658Orientation.signs 1 0x5471)) = box27658_15_gram136_run0 := by decide +kernel

theorem box27658_15_gram136_run : box27658_15_gram64_right.bind (run row27658Orientation.signs 1 0x5471) = box27658_15_gram136_run0 :=
  box27658_15_gram136_run0_eq

def box27658_15_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram136_run0 0 0 0 7 (92944708016892) false).map Grid.toRows)
def box27658_15_gram136_left : Option (Grid 12) := box27658_15_gram136_leftRows.map Grid.ofRows
theorem box27658_15_gram136_left_eq : splitChild? row27658Orientation.signs box27658_15_gram136_run0 0 0 0 7 (92944708016892) false = box27658_15_gram136_left := by decide +kernel

def box27658_15_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram136_run0 0 0 0 7 (92944708016892) true).map Grid.toRows)
def box27658_15_gram136_right : Option (Grid 12) := box27658_15_gram136_rightRows.map Grid.ofRows
theorem box27658_15_gram136_right_eq : splitChild? row27658Orientation.signs box27658_15_gram136_run0 0 0 0 7 (92944708016892) true = box27658_15_gram136_right := by decide +kernel

def box27658_15_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram136_left.bind (run row27658Orientation.signs 5 0x21303210213032707310))).map Grid.toRows)
def box27658_15_gram137_run0 : Option (Grid 12) := box27658_15_gram137_run0Rows.map Grid.ofRows
theorem box27658_15_gram137_run0_eq : (box27658_15_gram136_left.bind (run row27658Orientation.signs 5 0x21303210213032707310)) = box27658_15_gram137_run0 := by decide +kernel

theorem box27658_15_gram137_run : box27658_15_gram136_left.bind (run row27658Orientation.signs 5 0x21303210213032707310) = box27658_15_gram137_run0 :=
  box27658_15_gram137_run0_eq

def box27658_15_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram137_run0 0 0 1 7 (-82698042254575) false).map Grid.toRows)
def box27658_15_gram137_left : Option (Grid 12) := box27658_15_gram137_leftRows.map Grid.ofRows
theorem box27658_15_gram137_left_eq : splitChild? row27658Orientation.signs box27658_15_gram137_run0 0 0 1 7 (-82698042254575) false = box27658_15_gram137_left := by decide +kernel

def box27658_15_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram137_run0 0 0 1 7 (-82698042254575) true).map Grid.toRows)
def box27658_15_gram137_right : Option (Grid 12) := box27658_15_gram137_rightRows.map Grid.ofRows
theorem box27658_15_gram137_right_eq : splitChild? row27658Orientation.signs box27658_15_gram137_run0 0 0 1 7 (-82698042254575) true = box27658_15_gram137_right := by decide +kernel

def box27658_15_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram137_left.bind (run row27658Orientation.signs 3 0x507440714251))).map Grid.toRows)
def box27658_15_gram138_run0 : Option (Grid 12) := box27658_15_gram138_run0Rows.map Grid.ofRows
theorem box27658_15_gram138_run0_eq : (box27658_15_gram137_left.bind (run row27658Orientation.signs 3 0x507440714251)) = box27658_15_gram138_run0 := by decide +kernel

theorem box27658_15_gram138_run : box27658_15_gram137_left.bind (run row27658Orientation.signs 3 0x507440714251) = box27658_15_gram138_run0 :=
  box27658_15_gram138_run0_eq

def box27658_15_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram138_run0 0 0 0 7 (82433318673010) false).map Grid.toRows)
def box27658_15_gram138_left : Option (Grid 12) := box27658_15_gram138_leftRows.map Grid.ofRows
theorem box27658_15_gram138_left_eq : splitChild? row27658Orientation.signs box27658_15_gram138_run0 0 0 0 7 (82433318673010) false = box27658_15_gram138_left := by decide +kernel

def box27658_15_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram138_run0 0 0 0 7 (82433318673010) true).map Grid.toRows)
def box27658_15_gram138_right : Option (Grid 12) := box27658_15_gram138_rightRows.map Grid.ofRows
theorem box27658_15_gram138_right_eq : splitChild? row27658Orientation.signs box27658_15_gram138_run0 0 0 0 7 (82433318673010) true = box27658_15_gram138_right := by decide +kernel

def box27658_15_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram136_right.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
def box27658_15_gram166_run0 : Option (Grid 12) := box27658_15_gram166_run0Rows.map Grid.ofRows
theorem box27658_15_gram166_run0_eq : (box27658_15_gram136_right.bind (run row27658Orientation.signs 1 0x8071)) = box27658_15_gram166_run0 := by decide +kernel

theorem box27658_15_gram166_run : box27658_15_gram136_right.bind (run row27658Orientation.signs 1 0x8071) = box27658_15_gram166_run0 :=
  box27658_15_gram166_run0_eq

def box27658_15_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram166_run0 0 0 1 7 (-82698042254575) false).map Grid.toRows)
def box27658_15_gram166_left : Option (Grid 12) := box27658_15_gram166_leftRows.map Grid.ofRows
theorem box27658_15_gram166_left_eq : splitChild? row27658Orientation.signs box27658_15_gram166_run0 0 0 1 7 (-82698042254575) false = box27658_15_gram166_left := by decide +kernel

def box27658_15_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram166_run0 0 0 1 7 (-82698042254575) true).map Grid.toRows)
def box27658_15_gram166_right : Option (Grid 12) := box27658_15_gram166_rightRows.map Grid.ofRows
theorem box27658_15_gram166_right_eq : splitChild? row27658Orientation.signs box27658_15_gram166_run0 0 0 1 7 (-82698042254575) true = box27658_15_gram166_right := by decide +kernel

def box27658_15_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram166_left.bind (run row27658Orientation.signs 3 0xb38443505071))).map Grid.toRows)
def box27658_15_gram167_run0 : Option (Grid 12) := box27658_15_gram167_run0Rows.map Grid.ofRows
theorem box27658_15_gram167_run0_eq : (box27658_15_gram166_left.bind (run row27658Orientation.signs 3 0xb38443505071)) = box27658_15_gram167_run0 := by decide +kernel

theorem box27658_15_gram167_run : box27658_15_gram166_left.bind (run row27658Orientation.signs 3 0xb38443505071) = box27658_15_gram167_run0 :=
  box27658_15_gram167_run0_eq

def box27658_15_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram167_run0 0 0 0 7 (103456097360774) false).map Grid.toRows)
def box27658_15_gram167_left : Option (Grid 12) := box27658_15_gram167_leftRows.map Grid.ofRows
theorem box27658_15_gram167_left_eq : splitChild? row27658Orientation.signs box27658_15_gram167_run0 0 0 0 7 (103456097360774) false = box27658_15_gram167_left := by decide +kernel

def box27658_15_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram167_run0 0 0 0 7 (103456097360774) true).map Grid.toRows)
def box27658_15_gram167_right : Option (Grid 12) := box27658_15_gram167_rightRows.map Grid.ofRows
theorem box27658_15_gram167_right_eq : splitChild? row27658Orientation.signs box27658_15_gram167_run0 0 0 0 7 (103456097360774) true = box27658_15_gram167_right := by decide +kernel

def box27658_15_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram166_right.bind (run row27658Orientation.signs 1 0x5471))).map Grid.toRows)
def box27658_15_gram200_run0 : Option (Grid 12) := box27658_15_gram200_run0Rows.map Grid.ofRows
theorem box27658_15_gram200_run0_eq : (box27658_15_gram166_right.bind (run row27658Orientation.signs 1 0x5471)) = box27658_15_gram200_run0 := by decide +kernel

theorem box27658_15_gram200_run : box27658_15_gram166_right.bind (run row27658Orientation.signs 1 0x5471) = box27658_15_gram200_run0 :=
  box27658_15_gram200_run0_eq

def box27658_15_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram200_run0 0 0 0 7 (103456097360774) false).map Grid.toRows)
def box27658_15_gram200_left : Option (Grid 12) := box27658_15_gram200_leftRows.map Grid.ofRows
theorem box27658_15_gram200_left_eq : splitChild? row27658Orientation.signs box27658_15_gram200_run0 0 0 0 7 (103456097360774) false = box27658_15_gram200_left := by decide +kernel

def box27658_15_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram200_run0 0 0 0 7 (103456097360774) true).map Grid.toRows)
def box27658_15_gram200_right : Option (Grid 12) := box27658_15_gram200_rightRows.map Grid.ofRows
theorem box27658_15_gram200_right_eq : splitChild? row27658Orientation.signs box27658_15_gram200_run0 0 0 0 7 (103456097360774) true = box27658_15_gram200_right := by decide +kernel

theorem box27658_15_gram222_run : box27658_15_gram42_right.bind (run row27658Orientation.signs 0 0x0) = box27658_15_gram42_right :=
  run_from_zero row27658Orientation.signs 0 box27658_15_gram42_right

def box27658_15_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram42_right 0 0 1 7 (-72133708194380) false).map Grid.toRows)
def box27658_15_gram222_left : Option (Grid 12) := box27658_15_gram222_leftRows.map Grid.ofRows
theorem box27658_15_gram222_left_eq : splitChild? row27658Orientation.signs box27658_15_gram42_right 0 0 1 7 (-72133708194380) false = box27658_15_gram222_left := by decide +kernel

def box27658_15_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram42_right 0 0 1 7 (-72133708194380) true).map Grid.toRows)
def box27658_15_gram222_right : Option (Grid 12) := box27658_15_gram222_rightRows.map Grid.ofRows
theorem box27658_15_gram222_right_eq : splitChild? row27658Orientation.signs box27658_15_gram42_right 0 0 1 7 (-72133708194380) true = box27658_15_gram222_right := by decide +kernel

def box27658_15_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram222_left.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
def box27658_15_gram223_run0 : Option (Grid 12) := box27658_15_gram223_run0Rows.map Grid.ofRows
theorem box27658_15_gram223_run0_eq : (box27658_15_gram222_left.bind (run row27658Orientation.signs 1 0x8071)) = box27658_15_gram223_run0 := by decide +kernel

theorem box27658_15_gram223_run : box27658_15_gram222_left.bind (run row27658Orientation.signs 1 0x8071) = box27658_15_gram223_run0 :=
  box27658_15_gram223_run0_eq

def box27658_15_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram223_run0 0 0 0 7 (152236613684821) false).map Grid.toRows)
def box27658_15_gram223_left : Option (Grid 12) := box27658_15_gram223_leftRows.map Grid.ofRows
theorem box27658_15_gram223_left_eq : splitChild? row27658Orientation.signs box27658_15_gram223_run0 0 0 0 7 (152236613684821) false = box27658_15_gram223_left := by decide +kernel

def box27658_15_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram223_run0 0 0 0 7 (152236613684821) true).map Grid.toRows)
def box27658_15_gram223_right : Option (Grid 12) := box27658_15_gram223_rightRows.map Grid.ofRows
theorem box27658_15_gram223_right_eq : splitChild? row27658Orientation.signs box27658_15_gram223_run0 0 0 0 7 (152236613684821) true = box27658_15_gram223_right := by decide +kernel

theorem box27658_15_gram224_run : box27658_15_gram223_left.bind (run row27658Orientation.signs 0 0x0) = box27658_15_gram223_left :=
  run_from_zero row27658Orientation.signs 0 box27658_15_gram223_left

def box27658_15_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram223_left 0 0 0 7 (133102050194738) false).map Grid.toRows)
def box27658_15_gram224_left : Option (Grid 12) := box27658_15_gram224_leftRows.map Grid.ofRows
theorem box27658_15_gram224_left_eq : splitChild? row27658Orientation.signs box27658_15_gram223_left 0 0 0 7 (133102050194738) false = box27658_15_gram224_left := by decide +kernel

def box27658_15_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram223_left 0 0 0 7 (133102050194738) true).map Grid.toRows)
def box27658_15_gram224_right : Option (Grid 12) := box27658_15_gram224_rightRows.map Grid.ofRows
theorem box27658_15_gram224_right_eq : splitChild? row27658Orientation.signs box27658_15_gram223_left 0 0 0 7 (133102050194738) true = box27658_15_gram224_right := by decide +kernel

theorem box27658_15_gram225_run : box27658_15_gram224_left.bind (run row27658Orientation.signs 0 0x0) = box27658_15_gram224_left :=
  run_from_zero row27658Orientation.signs 0 box27658_15_gram224_left

def box27658_15_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram224_left 0 0 1 7 (-86962164823344) false).map Grid.toRows)
def box27658_15_gram225_left : Option (Grid 12) := box27658_15_gram225_leftRows.map Grid.ofRows
theorem box27658_15_gram225_left_eq : splitChild? row27658Orientation.signs box27658_15_gram224_left 0 0 1 7 (-86962164823344) false = box27658_15_gram225_left := by decide +kernel

def box27658_15_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram224_left 0 0 1 7 (-86962164823344) true).map Grid.toRows)
def box27658_15_gram225_right : Option (Grid 12) := box27658_15_gram225_rightRows.map Grid.ofRows
theorem box27658_15_gram225_right_eq : splitChild? row27658Orientation.signs box27658_15_gram224_left 0 0 1 7 (-86962164823344) true = box27658_15_gram225_right := by decide +kernel

def box27658_15_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram225_right.bind (run row27658Orientation.signs 5 0x97534350954054715071))).map Grid.toRows)
def box27658_15_gram227_run0 : Option (Grid 12) := box27658_15_gram227_run0Rows.map Grid.ofRows
theorem box27658_15_gram227_run0_eq : (box27658_15_gram225_right.bind (run row27658Orientation.signs 5 0x97534350954054715071)) = box27658_15_gram227_run0 := by decide +kernel

theorem box27658_15_gram227_run : box27658_15_gram225_right.bind (run row27658Orientation.signs 5 0x97534350954054715071) = box27658_15_gram227_run0 :=
  box27658_15_gram227_run0_eq

def box27658_15_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram227_run0 0 0 0 7 (123534768449697) false).map Grid.toRows)
def box27658_15_gram227_left : Option (Grid 12) := box27658_15_gram227_leftRows.map Grid.ofRows
theorem box27658_15_gram227_left_eq : splitChild? row27658Orientation.signs box27658_15_gram227_run0 0 0 0 7 (123534768449697) false = box27658_15_gram227_left := by decide +kernel

def box27658_15_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram227_run0 0 0 0 7 (123534768449697) true).map Grid.toRows)
def box27658_15_gram227_right : Option (Grid 12) := box27658_15_gram227_rightRows.map Grid.ofRows
theorem box27658_15_gram227_right_eq : splitChild? row27658Orientation.signs box27658_15_gram227_run0 0 0 0 7 (123534768449697) true = box27658_15_gram227_right := by decide +kernel

theorem box27658_15_gram228_run : box27658_15_gram227_left.bind (run row27658Orientation.signs 0 0x0) = box27658_15_gram227_left :=
  run_from_zero row27658Orientation.signs 0 box27658_15_gram227_left

def box27658_15_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram227_left 0 0 1 7 (-79547936508862) false).map Grid.toRows)
def box27658_15_gram228_left : Option (Grid 12) := box27658_15_gram228_leftRows.map Grid.ofRows
theorem box27658_15_gram228_left_eq : splitChild? row27658Orientation.signs box27658_15_gram227_left 0 0 1 7 (-79547936508862) false = box27658_15_gram228_left := by decide +kernel

def box27658_15_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram227_left 0 0 1 7 (-79547936508862) true).map Grid.toRows)
def box27658_15_gram228_right : Option (Grid 12) := box27658_15_gram228_rightRows.map Grid.ofRows
theorem box27658_15_gram228_right_eq : splitChild? row27658Orientation.signs box27658_15_gram227_left 0 0 1 7 (-79547936508862) true = box27658_15_gram228_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
