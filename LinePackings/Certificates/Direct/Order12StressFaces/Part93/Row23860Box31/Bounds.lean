module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23860 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23860_31_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23860Pattern row23860Cuts (209514139695972, 209698857649439)))).map Grid.toRows)
def box23860_31_start : Option (Grid 12) := box23860_31_startRows.map Grid.ofRows
theorem box23860_31_start_eq : (some (angleStart row23860Pattern row23860Cuts (209514139695972, 209698857649439))) = box23860_31_start := by decide +kernel

theorem box23860_31_gram0_run : box23860_31_start.bind (run row23860Orientation.signs 0 0x0) = box23860_31_start :=
  run_from_zero row23860Orientation.signs 0 box23860_31_start

def box23860_31_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_start 0 0 1 11 (114967598684500) false).map Grid.toRows)
def box23860_31_gram0_left : Option (Grid 12) := box23860_31_gram0_leftRows.map Grid.ofRows
theorem box23860_31_gram0_left_eq : splitChild? row23860Orientation.signs box23860_31_start 0 0 1 11 (114967598684500) false = box23860_31_gram0_left := by decide +kernel

def box23860_31_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_start 0 0 1 11 (114967598684500) true).map Grid.toRows)
def box23860_31_gram0_right : Option (Grid 12) := box23860_31_gram0_rightRows.map Grid.ofRows
theorem box23860_31_gram0_right_eq : splitChild? row23860Orientation.signs box23860_31_start 0 0 1 11 (114967598684500) true = box23860_31_gram0_right := by decide +kernel

def box23860_31_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram0_left.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box23860_31_gram1_run0 : Option (Grid 12) := box23860_31_gram1_run0Rows.map Grid.ofRows
theorem box23860_31_gram1_run0_eq : (box23860_31_gram0_left.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box23860_31_gram1_run0 := by decide +kernel

theorem box23860_31_gram1_run : box23860_31_gram0_left.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box23860_31_gram1_run0 :=
  box23860_31_gram1_run0_eq

def box23860_31_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram1_run0 0 0 1 11 (72696851406245) false).map Grid.toRows)
def box23860_31_gram1_left : Option (Grid 12) := box23860_31_gram1_leftRows.map Grid.ofRows
theorem box23860_31_gram1_left_eq : splitChild? row23860Orientation.signs box23860_31_gram1_run0 0 0 1 11 (72696851406245) false = box23860_31_gram1_left := by decide +kernel

def box23860_31_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram1_run0 0 0 1 11 (72696851406245) true).map Grid.toRows)
def box23860_31_gram1_right : Option (Grid 12) := box23860_31_gram1_rightRows.map Grid.ofRows
theorem box23860_31_gram1_right_eq : splitChild? row23860Orientation.signs box23860_31_gram1_run0 0 0 1 11 (72696851406245) true = box23860_31_gram1_right := by decide +kernel

theorem box23860_31_gram3_run : box23860_31_gram1_right.bind (run row23860Orientation.signs 0 0x0) = box23860_31_gram1_right :=
  run_from_zero row23860Orientation.signs 0 box23860_31_gram1_right

def box23860_31_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram1_right 0 0 0 5 (168859050847470) false).map Grid.toRows)
def box23860_31_gram3_left : Option (Grid 12) := box23860_31_gram3_leftRows.map Grid.ofRows
theorem box23860_31_gram3_left_eq : splitChild? row23860Orientation.signs box23860_31_gram1_right 0 0 0 5 (168859050847470) false = box23860_31_gram3_left := by decide +kernel

def box23860_31_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram1_right 0 0 0 5 (168859050847470) true).map Grid.toRows)
def box23860_31_gram3_right : Option (Grid 12) := box23860_31_gram3_rightRows.map Grid.ofRows
theorem box23860_31_gram3_right_eq : splitChild? row23860Orientation.signs box23860_31_gram1_right 0 0 0 5 (168859050847470) true = box23860_31_gram3_right := by decide +kernel

theorem box23860_31_gram5_run : box23860_31_gram3_right.bind (run row23860Orientation.signs 0 0x0) = box23860_31_gram3_right :=
  run_from_zero row23860Orientation.signs 0 box23860_31_gram3_right

def box23860_31_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram3_right 0 0 1 11 (93832225045372) false).map Grid.toRows)
def box23860_31_gram5_left : Option (Grid 12) := box23860_31_gram5_leftRows.map Grid.ofRows
theorem box23860_31_gram5_left_eq : splitChild? row23860Orientation.signs box23860_31_gram3_right 0 0 1 11 (93832225045372) false = box23860_31_gram5_left := by decide +kernel

def box23860_31_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram3_right 0 0 1 11 (93832225045372) true).map Grid.toRows)
def box23860_31_gram5_right : Option (Grid 12) := box23860_31_gram5_rightRows.map Grid.ofRows
theorem box23860_31_gram5_right_eq : splitChild? row23860Orientation.signs box23860_31_gram3_right 0 0 1 11 (93832225045372) true = box23860_31_gram5_right := by decide +kernel

def box23860_31_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1))).map Grid.toRows)
def box23860_31_gram6_run0 : Option (Grid 12) := box23860_31_gram6_run0Rows.map Grid.ofRows
theorem box23860_31_gram6_run0_eq : (box23860_31_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1)) = box23860_31_gram6_run0 := by decide +kernel

theorem box23860_31_gram6_run : box23860_31_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1) = box23860_31_gram6_run0 :=
  box23860_31_gram6_run0_eq

def box23860_31_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram6_run0 0 0 0 5 (189278954248454) false).map Grid.toRows)
def box23860_31_gram6_left : Option (Grid 12) := box23860_31_gram6_leftRows.map Grid.ofRows
theorem box23860_31_gram6_left_eq : splitChild? row23860Orientation.signs box23860_31_gram6_run0 0 0 0 5 (189278954248454) false = box23860_31_gram6_left := by decide +kernel

def box23860_31_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram6_run0 0 0 0 5 (189278954248454) true).map Grid.toRows)
def box23860_31_gram6_right : Option (Grid 12) := box23860_31_gram6_rightRows.map Grid.ofRows
theorem box23860_31_gram6_right_eq : splitChild? row23860Orientation.signs box23860_31_gram6_run0 0 0 0 5 (189278954248454) true = box23860_31_gram6_right := by decide +kernel

theorem box23860_31_gram7_run : box23860_31_gram6_left.bind (run row23860Orientation.signs 0 0x0) = box23860_31_gram6_left :=
  run_from_zero row23860Orientation.signs 0 box23860_31_gram6_left

def box23860_31_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram6_left 0 0 1 11 (83264538225808) false).map Grid.toRows)
def box23860_31_gram7_left : Option (Grid 12) := box23860_31_gram7_leftRows.map Grid.ofRows
theorem box23860_31_gram7_left_eq : splitChild? row23860Orientation.signs box23860_31_gram6_left 0 0 1 11 (83264538225808) false = box23860_31_gram7_left := by decide +kernel

def box23860_31_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram6_left 0 0 1 11 (83264538225808) true).map Grid.toRows)
def box23860_31_gram7_right : Option (Grid 12) := box23860_31_gram7_rightRows.map Grid.ofRows
theorem box23860_31_gram7_right_eq : splitChild? row23860Orientation.signs box23860_31_gram6_left 0 0 1 11 (83264538225808) true = box23860_31_gram7_right := by decide +kernel

def box23860_31_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram7_left.bind (run row23860Orientation.signs 7 0xa5b46052654061b54253405154b1))).map Grid.toRows)
def box23860_31_gram8_run0 : Option (Grid 12) := box23860_31_gram8_run0Rows.map Grid.ofRows
theorem box23860_31_gram8_run0_eq : (box23860_31_gram7_left.bind (run row23860Orientation.signs 7 0xa5b46052654061b54253405154b1)) = box23860_31_gram8_run0 := by decide +kernel

theorem box23860_31_gram8_run : box23860_31_gram7_left.bind (run row23860Orientation.signs 7 0xa5b46052654061b54253405154b1) = box23860_31_gram8_run0 :=
  box23860_31_gram8_run0_eq

def box23860_31_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram8_run0 0 0 0 5 (179069002547962) false).map Grid.toRows)
def box23860_31_gram8_left : Option (Grid 12) := box23860_31_gram8_leftRows.map Grid.ofRows
theorem box23860_31_gram8_left_eq : splitChild? row23860Orientation.signs box23860_31_gram8_run0 0 0 0 5 (179069002547962) false = box23860_31_gram8_left := by decide +kernel

def box23860_31_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram8_run0 0 0 0 5 (179069002547962) true).map Grid.toRows)
def box23860_31_gram8_right : Option (Grid 12) := box23860_31_gram8_rightRows.map Grid.ofRows
theorem box23860_31_gram8_right_eq : splitChild? row23860Orientation.signs box23860_31_gram8_run0 0 0 0 5 (179069002547962) true = box23860_31_gram8_right := by decide +kernel

def box23860_31_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram8_left.bind (run row23860Orientation.signs 26 0x4321213032104253a0727052753273212130712032107385a243a372753270324251213043103210738560524051432121505310))).map Grid.toRows)
def box23860_31_gram9_run0 : Option (Grid 12) := box23860_31_gram9_run0Rows.map Grid.ofRows
theorem box23860_31_gram9_run0_eq : (box23860_31_gram8_left.bind (run row23860Orientation.signs 26 0x4321213032104253a0727052753273212130712032107385a243a372753270324251213043103210738560524051432121505310)) = box23860_31_gram9_run0 := by decide +kernel

theorem box23860_31_gram9_run : box23860_31_gram8_left.bind (run row23860Orientation.signs 26 0x4321213032104253a0727052753273212130712032107385a243a372753270324251213043103210738560524051432121505310) = box23860_31_gram9_run0 :=
  box23860_31_gram9_run0_eq

def box23860_31_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram9_run0 0 0 1 11 (77980694816026) false).map Grid.toRows)
def box23860_31_gram9_left : Option (Grid 12) := box23860_31_gram9_leftRows.map Grid.ofRows
theorem box23860_31_gram9_left_eq : splitChild? row23860Orientation.signs box23860_31_gram9_run0 0 0 1 11 (77980694816026) false = box23860_31_gram9_left := by decide +kernel

def box23860_31_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram9_run0 0 0 1 11 (77980694816026) true).map Grid.toRows)
def box23860_31_gram9_right : Option (Grid 12) := box23860_31_gram9_rightRows.map Grid.ofRows
theorem box23860_31_gram9_right_eq : splitChild? row23860Orientation.signs box23860_31_gram9_run0 0 0 1 11 (77980694816026) true = box23860_31_gram9_right := by decide +kernel

def box23860_31_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram8_right.bind (run row23860Orientation.signs 14 0x32404253a243a3727032324073854253435140514321215095305310))).map Grid.toRows)
def box23860_31_gram18_run0 : Option (Grid 12) := box23860_31_gram18_run0Rows.map Grid.ofRows
theorem box23860_31_gram18_run0_eq : (box23860_31_gram8_right.bind (run row23860Orientation.signs 14 0x32404253a243a3727032324073854253435140514321215095305310)) = box23860_31_gram18_run0 := by decide +kernel

theorem box23860_31_gram18_run : box23860_31_gram8_right.bind (run row23860Orientation.signs 14 0x32404253a243a3727032324073854253435140514321215095305310) = box23860_31_gram18_run0 :=
  box23860_31_gram18_run0_eq

def box23860_31_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram18_run0 0 0 1 11 (77980694816026) false).map Grid.toRows)
def box23860_31_gram18_left : Option (Grid 12) := box23860_31_gram18_leftRows.map Grid.ofRows
theorem box23860_31_gram18_left_eq : splitChild? row23860Orientation.signs box23860_31_gram18_run0 0 0 1 11 (77980694816026) false = box23860_31_gram18_left := by decide +kernel

def box23860_31_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram18_run0 0 0 1 11 (77980694816026) true).map Grid.toRows)
def box23860_31_gram18_right : Option (Grid 12) := box23860_31_gram18_rightRows.map Grid.ofRows
theorem box23860_31_gram18_right_eq : splitChild? row23860Orientation.signs box23860_31_gram18_run0 0 0 1 11 (77980694816026) true = box23860_31_gram18_right := by decide +kernel

def box23860_31_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram18_right.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
def box23860_31_gram22_run0 : Option (Grid 12) := box23860_31_gram22_run0Rows.map Grid.ofRows
theorem box23860_31_gram22_run0_eq : (box23860_31_gram18_right.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_31_gram22_run0 := by decide +kernel

theorem box23860_31_gram22_run : box23860_31_gram18_right.bind (run row23860Orientation.signs 1 0x54b1) = box23860_31_gram22_run0 :=
  box23860_31_gram22_run0_eq

def box23860_31_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram22_run0 0 0 0 5 (184173978398208) false).map Grid.toRows)
def box23860_31_gram22_left : Option (Grid 12) := box23860_31_gram22_leftRows.map Grid.ofRows
theorem box23860_31_gram22_left_eq : splitChild? row23860Orientation.signs box23860_31_gram22_run0 0 0 0 5 (184173978398208) false = box23860_31_gram22_left := by decide +kernel

def box23860_31_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram22_run0 0 0 0 5 (184173978398208) true).map Grid.toRows)
def box23860_31_gram22_right : Option (Grid 12) := box23860_31_gram22_rightRows.map Grid.ofRows
theorem box23860_31_gram22_right_eq : splitChild? row23860Orientation.signs box23860_31_gram22_run0 0 0 0 5 (184173978398208) true = box23860_31_gram22_right := by decide +kernel

def box23860_31_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram7_right.bind (run row23860Orientation.signs 5 0x6052654161b061b5b051))).map Grid.toRows)
def box23860_31_gram33_run0 : Option (Grid 12) := box23860_31_gram33_run0Rows.map Grid.ofRows
theorem box23860_31_gram33_run0_eq : (box23860_31_gram7_right.bind (run row23860Orientation.signs 5 0x6052654161b061b5b051)) = box23860_31_gram33_run0 := by decide +kernel

theorem box23860_31_gram33_run : box23860_31_gram7_right.bind (run row23860Orientation.signs 5 0x6052654161b061b5b051) = box23860_31_gram33_run0 :=
  box23860_31_gram33_run0_eq

def box23860_31_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram33_run0 0 0 0 5 (179069002547962) false).map Grid.toRows)
def box23860_31_gram33_left : Option (Grid 12) := box23860_31_gram33_leftRows.map Grid.ofRows
theorem box23860_31_gram33_left_eq : splitChild? row23860Orientation.signs box23860_31_gram33_run0 0 0 0 5 (179069002547962) false = box23860_31_gram33_left := by decide +kernel

def box23860_31_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram33_run0 0 0 0 5 (179069002547962) true).map Grid.toRows)
def box23860_31_gram33_right : Option (Grid 12) := box23860_31_gram33_rightRows.map Grid.ofRows
theorem box23860_31_gram33_right_eq : splitChild? row23860Orientation.signs box23860_31_gram33_run0 0 0 0 5 (179069002547962) true = box23860_31_gram33_right := by decide +kernel

def box23860_31_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram33_right.bind (run row23860Orientation.signs 3 0xa5b432505310))).map Grid.toRows)
def box23860_31_gram45_run0 : Option (Grid 12) := box23860_31_gram45_run0Rows.map Grid.ofRows
theorem box23860_31_gram45_run0_eq : (box23860_31_gram33_right.bind (run row23860Orientation.signs 3 0xa5b432505310)) = box23860_31_gram45_run0 := by decide +kernel

theorem box23860_31_gram45_run : box23860_31_gram33_right.bind (run row23860Orientation.signs 3 0xa5b432505310) = box23860_31_gram45_run0 :=
  box23860_31_gram45_run0_eq

def box23860_31_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram45_run0 0 0 1 11 (88548381635590) false).map Grid.toRows)
def box23860_31_gram45_left : Option (Grid 12) := box23860_31_gram45_leftRows.map Grid.ofRows
theorem box23860_31_gram45_left_eq : splitChild? row23860Orientation.signs box23860_31_gram45_run0 0 0 1 11 (88548381635590) false = box23860_31_gram45_left := by decide +kernel

def box23860_31_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram45_run0 0 0 1 11 (88548381635590) true).map Grid.toRows)
def box23860_31_gram45_right : Option (Grid 12) := box23860_31_gram45_rightRows.map Grid.ofRows
theorem box23860_31_gram45_right_eq : splitChild? row23860Orientation.signs box23860_31_gram45_run0 0 0 1 11 (88548381635590) true = box23860_31_gram45_right := by decide +kernel

def box23860_31_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram45_left.bind (run row23860Orientation.signs 11 0x324080b4425332404253a372703243514051738554b1))).map Grid.toRows)
def box23860_31_gram46_run0 : Option (Grid 12) := box23860_31_gram46_run0Rows.map Grid.ofRows
theorem box23860_31_gram46_run0_eq : (box23860_31_gram45_left.bind (run row23860Orientation.signs 11 0x324080b4425332404253a372703243514051738554b1)) = box23860_31_gram46_run0 := by decide +kernel

theorem box23860_31_gram46_run : box23860_31_gram45_left.bind (run row23860Orientation.signs 11 0x324080b4425332404253a372703243514051738554b1) = box23860_31_gram46_run0 :=
  box23860_31_gram46_run0_eq

def box23860_31_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram46_run0 0 0 0 5 (184173978398208) false).map Grid.toRows)
def box23860_31_gram46_left : Option (Grid 12) := box23860_31_gram46_leftRows.map Grid.ofRows
theorem box23860_31_gram46_left_eq : splitChild? row23860Orientation.signs box23860_31_gram46_run0 0 0 0 5 (184173978398208) false = box23860_31_gram46_left := by decide +kernel

def box23860_31_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram46_run0 0 0 0 5 (184173978398208) true).map Grid.toRows)
def box23860_31_gram46_right : Option (Grid 12) := box23860_31_gram46_rightRows.map Grid.ofRows
theorem box23860_31_gram46_right_eq : splitChild? row23860Orientation.signs box23860_31_gram46_run0 0 0 0 5 (184173978398208) true = box23860_31_gram46_right := by decide +kernel

def box23860_31_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram45_right.bind (run row23860Orientation.signs 7 0x80b4703265b1405161b5738554b1))).map Grid.toRows)
def box23860_31_gram57_run0 : Option (Grid 12) := box23860_31_gram57_run0Rows.map Grid.ofRows
theorem box23860_31_gram57_run0_eq : (box23860_31_gram45_right.bind (run row23860Orientation.signs 7 0x80b4703265b1405161b5738554b1)) = box23860_31_gram57_run0 := by decide +kernel

theorem box23860_31_gram57_run : box23860_31_gram45_right.bind (run row23860Orientation.signs 7 0x80b4703265b1405161b5738554b1) = box23860_31_gram57_run0 :=
  box23860_31_gram57_run0_eq

def box23860_31_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram57_run0 0 0 0 5 (184173978398208) false).map Grid.toRows)
def box23860_31_gram57_left : Option (Grid 12) := box23860_31_gram57_leftRows.map Grid.ofRows
theorem box23860_31_gram57_left_eq : splitChild? row23860Orientation.signs box23860_31_gram57_run0 0 0 0 5 (184173978398208) false = box23860_31_gram57_left := by decide +kernel

def box23860_31_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram57_run0 0 0 0 5 (184173978398208) true).map Grid.toRows)
def box23860_31_gram57_right : Option (Grid 12) := box23860_31_gram57_rightRows.map Grid.ofRows
theorem box23860_31_gram57_right_eq : splitChild? row23860Orientation.signs box23860_31_gram57_run0 0 0 0 5 (184173978398208) true = box23860_31_gram57_right := by decide +kernel

def box23860_31_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram6_right.bind (run row23860Orientation.signs 1 0x61b5))).map Grid.toRows)
def box23860_31_gram72_run0 : Option (Grid 12) := box23860_31_gram72_run0Rows.map Grid.ofRows
theorem box23860_31_gram72_run0_eq : (box23860_31_gram6_right.bind (run row23860Orientation.signs 1 0x61b5)) = box23860_31_gram72_run0 := by decide +kernel

theorem box23860_31_gram72_run : box23860_31_gram6_right.bind (run row23860Orientation.signs 1 0x61b5) = box23860_31_gram72_run0 :=
  box23860_31_gram72_run0_eq

def box23860_31_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram72_run0 0 0 1 11 (83264538225808) false).map Grid.toRows)
def box23860_31_gram72_left : Option (Grid 12) := box23860_31_gram72_leftRows.map Grid.ofRows
theorem box23860_31_gram72_left_eq : splitChild? row23860Orientation.signs box23860_31_gram72_run0 0 0 1 11 (83264538225808) false = box23860_31_gram72_left := by decide +kernel

def box23860_31_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram72_run0 0 0 1 11 (83264538225808) true).map Grid.toRows)
def box23860_31_gram72_right : Option (Grid 12) := box23860_31_gram72_rightRows.map Grid.ofRows
theorem box23860_31_gram72_right_eq : splitChild? row23860Orientation.signs box23860_31_gram72_run0 0 0 1 11 (83264538225808) true = box23860_31_gram72_right := by decide +kernel

def box23860_31_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram72_left.bind (run row23860Orientation.signs 1 0xa5b4))).map Grid.toRows)
def box23860_31_gram73_run0 : Option (Grid 12) := box23860_31_gram73_run0Rows.map Grid.ofRows
theorem box23860_31_gram73_run0_eq : (box23860_31_gram72_left.bind (run row23860Orientation.signs 1 0xa5b4)) = box23860_31_gram73_run0 := by decide +kernel

theorem box23860_31_gram73_run : box23860_31_gram72_left.bind (run row23860Orientation.signs 1 0xa5b4) = box23860_31_gram73_run0 :=
  box23860_31_gram73_run0_eq

def box23860_31_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram73_run0 0 0 0 5 (199488905948946) false).map Grid.toRows)
def box23860_31_gram73_left : Option (Grid 12) := box23860_31_gram73_leftRows.map Grid.ofRows
theorem box23860_31_gram73_left_eq : splitChild? row23860Orientation.signs box23860_31_gram73_run0 0 0 0 5 (199488905948946) false = box23860_31_gram73_left := by decide +kernel

def box23860_31_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram73_run0 0 0 0 5 (199488905948946) true).map Grid.toRows)
def box23860_31_gram73_right : Option (Grid 12) := box23860_31_gram73_rightRows.map Grid.ofRows
theorem box23860_31_gram73_right_eq : splitChild? row23860Orientation.signs box23860_31_gram73_run0 0 0 0 5 (199488905948946) true = box23860_31_gram73_right := by decide +kernel

def box23860_31_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram73_left.bind (run row23860Orientation.signs 8 0x70323240738542534351405195305310))).map Grid.toRows)
def box23860_31_gram74_run0 : Option (Grid 12) := box23860_31_gram74_run0Rows.map Grid.ofRows
theorem box23860_31_gram74_run0_eq : (box23860_31_gram73_left.bind (run row23860Orientation.signs 8 0x70323240738542534351405195305310)) = box23860_31_gram74_run0 := by decide +kernel

theorem box23860_31_gram74_run : box23860_31_gram73_left.bind (run row23860Orientation.signs 8 0x70323240738542534351405195305310) = box23860_31_gram74_run0 :=
  box23860_31_gram74_run0_eq

def box23860_31_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram74_run0 0 0 1 11 (77980694816026) false).map Grid.toRows)
def box23860_31_gram74_left : Option (Grid 12) := box23860_31_gram74_leftRows.map Grid.ofRows
theorem box23860_31_gram74_left_eq : splitChild? row23860Orientation.signs box23860_31_gram74_run0 0 0 1 11 (77980694816026) false = box23860_31_gram74_left := by decide +kernel

def box23860_31_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram74_run0 0 0 1 11 (77980694816026) true).map Grid.toRows)
def box23860_31_gram74_right : Option (Grid 12) := box23860_31_gram74_rightRows.map Grid.ofRows
theorem box23860_31_gram74_right_eq : splitChild? row23860Orientation.signs box23860_31_gram74_run0 0 0 1 11 (77980694816026) true = box23860_31_gram74_right := by decide +kernel

def box23860_31_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram74_right.bind (run row23860Orientation.signs 8 0x4253a372435164b03240425354b1b051))).map Grid.toRows)
def box23860_31_gram78_run0 : Option (Grid 12) := box23860_31_gram78_run0Rows.map Grid.ofRows
theorem box23860_31_gram78_run0_eq : (box23860_31_gram74_right.bind (run row23860Orientation.signs 8 0x4253a372435164b03240425354b1b051)) = box23860_31_gram78_run0 := by decide +kernel

theorem box23860_31_gram78_run : box23860_31_gram74_right.bind (run row23860Orientation.signs 8 0x4253a372435164b03240425354b1b051) = box23860_31_gram78_run0 :=
  box23860_31_gram78_run0_eq

def box23860_31_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram78_run0 0 0 0 5 (194383930098700) false).map Grid.toRows)
def box23860_31_gram78_left : Option (Grid 12) := box23860_31_gram78_leftRows.map Grid.ofRows
theorem box23860_31_gram78_left_eq : splitChild? row23860Orientation.signs box23860_31_gram78_run0 0 0 0 5 (194383930098700) false = box23860_31_gram78_left := by decide +kernel

def box23860_31_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram78_run0 0 0 0 5 (194383930098700) true).map Grid.toRows)
def box23860_31_gram78_right : Option (Grid 12) := box23860_31_gram78_rightRows.map Grid.ofRows
theorem box23860_31_gram78_right_eq : splitChild? row23860Orientation.signs box23860_31_gram78_run0 0 0 0 5 (194383930098700) true = box23860_31_gram78_right := by decide +kernel

def box23860_31_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram73_right.bind (run row23860Orientation.signs 9 0x654363427032324042534351405195305310))).map Grid.toRows)
def box23860_31_gram93_run0 : Option (Grid 12) := box23860_31_gram93_run0Rows.map Grid.ofRows
theorem box23860_31_gram93_run0_eq : (box23860_31_gram73_right.bind (run row23860Orientation.signs 9 0x654363427032324042534351405195305310)) = box23860_31_gram93_run0 := by decide +kernel

theorem box23860_31_gram93_run : box23860_31_gram73_right.bind (run row23860Orientation.signs 9 0x654363427032324042534351405195305310) = box23860_31_gram93_run0 :=
  box23860_31_gram93_run0_eq

def box23860_31_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram93_run0 0 0 1 11 (77980694816026) false).map Grid.toRows)
def box23860_31_gram93_left : Option (Grid 12) := box23860_31_gram93_leftRows.map Grid.ofRows
theorem box23860_31_gram93_left_eq : splitChild? row23860Orientation.signs box23860_31_gram93_run0 0 0 1 11 (77980694816026) false = box23860_31_gram93_left := by decide +kernel

def box23860_31_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram93_run0 0 0 1 11 (77980694816026) true).map Grid.toRows)
def box23860_31_gram93_right : Option (Grid 12) := box23860_31_gram93_rightRows.map Grid.ofRows
theorem box23860_31_gram93_right_eq : splitChild? row23860Orientation.signs box23860_31_gram93_run0 0 0 1 11 (77980694816026) true = box23860_31_gram93_right := by decide +kernel

def box23860_31_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram93_right.bind (run row23860Orientation.signs 6 0xa37291b0b960738554b1b051))).map Grid.toRows)
def box23860_31_gram97_run0 : Option (Grid 12) := box23860_31_gram97_run0Rows.map Grid.ofRows
theorem box23860_31_gram97_run0_eq : (box23860_31_gram93_right.bind (run row23860Orientation.signs 6 0xa37291b0b960738554b1b051)) = box23860_31_gram97_run0 := by decide +kernel

theorem box23860_31_gram97_run : box23860_31_gram93_right.bind (run row23860Orientation.signs 6 0xa37291b0b960738554b1b051) = box23860_31_gram97_run0 :=
  box23860_31_gram97_run0_eq

def box23860_31_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram97_run0 0 0 0 5 (204593881799192) false).map Grid.toRows)
def box23860_31_gram97_left : Option (Grid 12) := box23860_31_gram97_leftRows.map Grid.ofRows
theorem box23860_31_gram97_left_eq : splitChild? row23860Orientation.signs box23860_31_gram97_run0 0 0 0 5 (204593881799192) false = box23860_31_gram97_left := by decide +kernel

def box23860_31_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram97_run0 0 0 0 5 (204593881799192) true).map Grid.toRows)
def box23860_31_gram97_right : Option (Grid 12) := box23860_31_gram97_rightRows.map Grid.ofRows
theorem box23860_31_gram97_right_eq : splitChild? row23860Orientation.signs box23860_31_gram97_run0 0 0 0 5 (204593881799192) true = box23860_31_gram97_right := by decide +kernel

def box23860_31_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram72_right.bind (run row23860Orientation.signs 1 0xa5b4))).map Grid.toRows)
def box23860_31_gram108_run0 : Option (Grid 12) := box23860_31_gram108_run0Rows.map Grid.ofRows
theorem box23860_31_gram108_run0_eq : (box23860_31_gram72_right.bind (run row23860Orientation.signs 1 0xa5b4)) = box23860_31_gram108_run0 := by decide +kernel

theorem box23860_31_gram108_run : box23860_31_gram72_right.bind (run row23860Orientation.signs 1 0xa5b4) = box23860_31_gram108_run0 :=
  box23860_31_gram108_run0_eq

def box23860_31_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram108_run0 0 0 0 5 (199488905948946) false).map Grid.toRows)
def box23860_31_gram108_left : Option (Grid 12) := box23860_31_gram108_leftRows.map Grid.ofRows
theorem box23860_31_gram108_left_eq : splitChild? row23860Orientation.signs box23860_31_gram108_run0 0 0 0 5 (199488905948946) false = box23860_31_gram108_left := by decide +kernel

def box23860_31_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram108_run0 0 0 0 5 (199488905948946) true).map Grid.toRows)
def box23860_31_gram108_right : Option (Grid 12) := box23860_31_gram108_rightRows.map Grid.ofRows
theorem box23860_31_gram108_right_eq : splitChild? row23860Orientation.signs box23860_31_gram108_run0 0 0 0 5 (199488905948946) true = box23860_31_gram108_right := by decide +kernel

def box23860_31_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram108_left.bind (run row23860Orientation.signs 2 0x95305310))).map Grid.toRows)
def box23860_31_gram109_run0 : Option (Grid 12) := box23860_31_gram109_run0Rows.map Grid.ofRows
theorem box23860_31_gram109_run0_eq : (box23860_31_gram108_left.bind (run row23860Orientation.signs 2 0x95305310)) = box23860_31_gram109_run0 := by decide +kernel

theorem box23860_31_gram109_run : box23860_31_gram108_left.bind (run row23860Orientation.signs 2 0x95305310) = box23860_31_gram109_run0 :=
  box23860_31_gram109_run0_eq

def box23860_31_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram109_run0 0 0 1 11 (88548381635590) false).map Grid.toRows)
def box23860_31_gram109_left : Option (Grid 12) := box23860_31_gram109_leftRows.map Grid.ofRows
theorem box23860_31_gram109_left_eq : splitChild? row23860Orientation.signs box23860_31_gram109_run0 0 0 1 11 (88548381635590) false = box23860_31_gram109_left := by decide +kernel

def box23860_31_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram109_run0 0 0 1 11 (88548381635590) true).map Grid.toRows)
def box23860_31_gram109_right : Option (Grid 12) := box23860_31_gram109_rightRows.map Grid.ofRows
theorem box23860_31_gram109_right_eq : splitChild? row23860Orientation.signs box23860_31_gram109_run0 0 0 1 11 (88548381635590) true = box23860_31_gram109_right := by decide +kernel

def box23860_31_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram109_left.bind (run row23860Orientation.signs 7 0x7032324042534351405154b1b051))).map Grid.toRows)
def box23860_31_gram110_run0 : Option (Grid 12) := box23860_31_gram110_run0Rows.map Grid.ofRows
theorem box23860_31_gram110_run0_eq : (box23860_31_gram109_left.bind (run row23860Orientation.signs 7 0x7032324042534351405154b1b051)) = box23860_31_gram110_run0 := by decide +kernel

theorem box23860_31_gram110_run : box23860_31_gram109_left.bind (run row23860Orientation.signs 7 0x7032324042534351405154b1b051) = box23860_31_gram110_run0 :=
  box23860_31_gram110_run0_eq

def box23860_31_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram110_run0 0 0 0 5 (194383930098700) false).map Grid.toRows)
def box23860_31_gram110_left : Option (Grid 12) := box23860_31_gram110_leftRows.map Grid.ofRows
theorem box23860_31_gram110_left_eq : splitChild? row23860Orientation.signs box23860_31_gram110_run0 0 0 0 5 (194383930098700) false = box23860_31_gram110_left := by decide +kernel

def box23860_31_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram110_run0 0 0 0 5 (194383930098700) true).map Grid.toRows)
def box23860_31_gram110_right : Option (Grid 12) := box23860_31_gram110_rightRows.map Grid.ofRows
theorem box23860_31_gram110_right_eq : splitChild? row23860Orientation.signs box23860_31_gram110_run0 0 0 0 5 (194383930098700) true = box23860_31_gram110_right := by decide +kernel

def box23860_31_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram109_right.bind (run row23860Orientation.signs 9 0x7032324042534351405191b0b96054b1b051))).map Grid.toRows)
def box23860_31_gram123_run0 : Option (Grid 12) := box23860_31_gram123_run0Rows.map Grid.ofRows
theorem box23860_31_gram123_run0_eq : (box23860_31_gram109_right.bind (run row23860Orientation.signs 9 0x7032324042534351405191b0b96054b1b051)) = box23860_31_gram123_run0 := by decide +kernel

theorem box23860_31_gram123_run : box23860_31_gram109_right.bind (run row23860Orientation.signs 9 0x7032324042534351405191b0b96054b1b051) = box23860_31_gram123_run0 :=
  box23860_31_gram123_run0_eq

def box23860_31_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram123_run0 0 0 0 5 (194383930098700) false).map Grid.toRows)
def box23860_31_gram123_left : Option (Grid 12) := box23860_31_gram123_leftRows.map Grid.ofRows
theorem box23860_31_gram123_left_eq : splitChild? row23860Orientation.signs box23860_31_gram123_run0 0 0 0 5 (194383930098700) false = box23860_31_gram123_left := by decide +kernel

def box23860_31_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram123_run0 0 0 0 5 (194383930098700) true).map Grid.toRows)
def box23860_31_gram123_right : Option (Grid 12) := box23860_31_gram123_rightRows.map Grid.ofRows
theorem box23860_31_gram123_right_eq : splitChild? row23860Orientation.signs box23860_31_gram123_run0 0 0 0 5 (194383930098700) true = box23860_31_gram123_right := by decide +kernel

def box23860_31_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram108_right.bind (run row23860Orientation.signs 2 0x95305310))).map Grid.toRows)
def box23860_31_gram138_run0 : Option (Grid 12) := box23860_31_gram138_run0Rows.map Grid.ofRows
theorem box23860_31_gram138_run0_eq : (box23860_31_gram108_right.bind (run row23860Orientation.signs 2 0x95305310)) = box23860_31_gram138_run0 := by decide +kernel

theorem box23860_31_gram138_run : box23860_31_gram108_right.bind (run row23860Orientation.signs 2 0x95305310) = box23860_31_gram138_run0 :=
  box23860_31_gram138_run0_eq

def box23860_31_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram138_run0 0 0 1 11 (88548381635590) false).map Grid.toRows)
def box23860_31_gram138_left : Option (Grid 12) := box23860_31_gram138_leftRows.map Grid.ofRows
theorem box23860_31_gram138_left_eq : splitChild? row23860Orientation.signs box23860_31_gram138_run0 0 0 1 11 (88548381635590) false = box23860_31_gram138_left := by decide +kernel

def box23860_31_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram138_run0 0 0 1 11 (88548381635590) true).map Grid.toRows)
def box23860_31_gram138_right : Option (Grid 12) := box23860_31_gram138_rightRows.map Grid.ofRows
theorem box23860_31_gram138_right_eq : splitChild? row23860Orientation.signs box23860_31_gram138_run0 0 0 1 11 (88548381635590) true = box23860_31_gram138_right := by decide +kernel

def box23860_31_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram138_left.bind (run row23860Orientation.signs 8 0xa3727032324073854253435154b1b051))).map Grid.toRows)
def box23860_31_gram139_run0 : Option (Grid 12) := box23860_31_gram139_run0Rows.map Grid.ofRows
theorem box23860_31_gram139_run0_eq : (box23860_31_gram138_left.bind (run row23860Orientation.signs 8 0xa3727032324073854253435154b1b051)) = box23860_31_gram139_run0 := by decide +kernel

theorem box23860_31_gram139_run : box23860_31_gram138_left.bind (run row23860Orientation.signs 8 0xa3727032324073854253435154b1b051) = box23860_31_gram139_run0 :=
  box23860_31_gram139_run0_eq

def box23860_31_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram139_run0 0 0 0 5 (204593881799192) false).map Grid.toRows)
def box23860_31_gram139_left : Option (Grid 12) := box23860_31_gram139_leftRows.map Grid.ofRows
theorem box23860_31_gram139_left_eq : splitChild? row23860Orientation.signs box23860_31_gram139_run0 0 0 0 5 (204593881799192) false = box23860_31_gram139_left := by decide +kernel

def box23860_31_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram139_run0 0 0 0 5 (204593881799192) true).map Grid.toRows)
def box23860_31_gram139_right : Option (Grid 12) := box23860_31_gram139_rightRows.map Grid.ofRows
theorem box23860_31_gram139_right_eq : splitChild? row23860Orientation.signs box23860_31_gram139_run0 0 0 0 5 (204593881799192) true = box23860_31_gram139_right := by decide +kernel

def box23860_31_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram138_right.bind (run row23860Orientation.signs 8 0xa3727032324073854253435154b1b051))).map Grid.toRows)
def box23860_31_gram150_run0 : Option (Grid 12) := box23860_31_gram150_run0Rows.map Grid.ofRows
theorem box23860_31_gram150_run0_eq : (box23860_31_gram138_right.bind (run row23860Orientation.signs 8 0xa3727032324073854253435154b1b051)) = box23860_31_gram150_run0 := by decide +kernel

theorem box23860_31_gram150_run : box23860_31_gram138_right.bind (run row23860Orientation.signs 8 0xa3727032324073854253435154b1b051) = box23860_31_gram150_run0 :=
  box23860_31_gram150_run0_eq

def box23860_31_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram150_run0 0 0 0 5 (204593881799192) false).map Grid.toRows)
def box23860_31_gram150_left : Option (Grid 12) := box23860_31_gram150_leftRows.map Grid.ofRows
theorem box23860_31_gram150_left_eq : splitChild? row23860Orientation.signs box23860_31_gram150_run0 0 0 0 5 (204593881799192) false = box23860_31_gram150_left := by decide +kernel

def box23860_31_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram150_run0 0 0 0 5 (204593881799192) true).map Grid.toRows)
def box23860_31_gram150_right : Option (Grid 12) := box23860_31_gram150_rightRows.map Grid.ofRows
theorem box23860_31_gram150_right_eq : splitChild? row23860Orientation.signs box23860_31_gram150_run0 0 0 0 5 (204593881799192) true = box23860_31_gram150_right := by decide +kernel

def box23860_31_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram5_right.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
def box23860_31_gram161_run0 : Option (Grid 12) := box23860_31_gram161_run0Rows.map Grid.ofRows
theorem box23860_31_gram161_run0_eq : (box23860_31_gram5_right.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_31_gram161_run0 := by decide +kernel

theorem box23860_31_gram161_run : box23860_31_gram5_right.bind (run row23860Orientation.signs 1 0x54b1) = box23860_31_gram161_run0 :=
  box23860_31_gram161_run0_eq

def box23860_31_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram161_run0 0 0 0 5 (189278954248454) false).map Grid.toRows)
def box23860_31_gram161_left : Option (Grid 12) := box23860_31_gram161_leftRows.map Grid.ofRows
theorem box23860_31_gram161_left_eq : splitChild? row23860Orientation.signs box23860_31_gram161_run0 0 0 0 5 (189278954248454) false = box23860_31_gram161_left := by decide +kernel

def box23860_31_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram161_run0 0 0 0 5 (189278954248454) true).map Grid.toRows)
def box23860_31_gram161_right : Option (Grid 12) := box23860_31_gram161_rightRows.map Grid.ofRows
theorem box23860_31_gram161_right_eq : splitChild? row23860Orientation.signs box23860_31_gram161_run0 0 0 0 5 (189278954248454) true = box23860_31_gram161_right := by decide +kernel

def box23860_31_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram161_left.bind (run row23860Orientation.signs 1 0x8051))).map Grid.toRows)
def box23860_31_gram162_run0 : Option (Grid 12) := box23860_31_gram162_run0Rows.map Grid.ofRows
theorem box23860_31_gram162_run0_eq : (box23860_31_gram161_left.bind (run row23860Orientation.signs 1 0x8051)) = box23860_31_gram162_run0 := by decide +kernel

theorem box23860_31_gram162_run : box23860_31_gram161_left.bind (run row23860Orientation.signs 1 0x8051) = box23860_31_gram162_run0 :=
  box23860_31_gram162_run0_eq

def box23860_31_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram162_run0 0 0 1 11 (104399911864936) false).map Grid.toRows)
def box23860_31_gram162_left : Option (Grid 12) := box23860_31_gram162_leftRows.map Grid.ofRows
theorem box23860_31_gram162_left_eq : splitChild? row23860Orientation.signs box23860_31_gram162_run0 0 0 1 11 (104399911864936) false = box23860_31_gram162_left := by decide +kernel

def box23860_31_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram162_run0 0 0 1 11 (104399911864936) true).map Grid.toRows)
def box23860_31_gram162_right : Option (Grid 12) := box23860_31_gram162_rightRows.map Grid.ofRows
theorem box23860_31_gram162_right_eq : splitChild? row23860Orientation.signs box23860_31_gram162_run0 0 0 1 11 (104399911864936) true = box23860_31_gram162_right := by decide +kernel

def box23860_31_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram162_left.bind (run row23860Orientation.signs 6 0x43104051654161b061b5b051))).map Grid.toRows)
def box23860_31_gram163_run0 : Option (Grid 12) := box23860_31_gram163_run0Rows.map Grid.ofRows
theorem box23860_31_gram163_run0_eq : (box23860_31_gram162_left.bind (run row23860Orientation.signs 6 0x43104051654161b061b5b051)) = box23860_31_gram163_run0 := by decide +kernel

theorem box23860_31_gram163_run : box23860_31_gram162_left.bind (run row23860Orientation.signs 6 0x43104051654161b061b5b051) = box23860_31_gram163_run0 :=
  box23860_31_gram163_run0_eq

def box23860_31_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram163_run0 0 0 0 5 (179069002547962) false).map Grid.toRows)
def box23860_31_gram163_left : Option (Grid 12) := box23860_31_gram163_leftRows.map Grid.ofRows
theorem box23860_31_gram163_left_eq : splitChild? row23860Orientation.signs box23860_31_gram163_run0 0 0 0 5 (179069002547962) false = box23860_31_gram163_left := by decide +kernel

def box23860_31_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram163_run0 0 0 0 5 (179069002547962) true).map Grid.toRows)
def box23860_31_gram163_right : Option (Grid 12) := box23860_31_gram163_rightRows.map Grid.ofRows
theorem box23860_31_gram163_right_eq : splitChild? row23860Orientation.signs box23860_31_gram163_run0 0 0 0 5 (179069002547962) true = box23860_31_gram163_right := by decide +kernel

def box23860_31_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram163_right.bind (run row23860Orientation.signs 2 0xa5b45310))).map Grid.toRows)
def box23860_31_gram173_run0 : Option (Grid 12) := box23860_31_gram173_run0Rows.map Grid.ofRows
theorem box23860_31_gram173_run0_eq : (box23860_31_gram163_right.bind (run row23860Orientation.signs 2 0xa5b45310)) = box23860_31_gram173_run0 := by decide +kernel

theorem box23860_31_gram173_run : box23860_31_gram163_right.bind (run row23860Orientation.signs 2 0xa5b45310) = box23860_31_gram173_run0 :=
  box23860_31_gram173_run0_eq

def box23860_31_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram173_run0 0 0 1 11 (99116068455154) false).map Grid.toRows)
def box23860_31_gram173_left : Option (Grid 12) := box23860_31_gram173_leftRows.map Grid.ofRows
theorem box23860_31_gram173_left_eq : splitChild? row23860Orientation.signs box23860_31_gram173_run0 0 0 1 11 (99116068455154) false = box23860_31_gram173_left := by decide +kernel

def box23860_31_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram173_run0 0 0 1 11 (99116068455154) true).map Grid.toRows)
def box23860_31_gram173_right : Option (Grid 12) := box23860_31_gram173_rightRows.map Grid.ofRows
theorem box23860_31_gram173_right_eq : splitChild? row23860Orientation.signs box23860_31_gram173_run0 0 0 1 11 (99116068455154) true = box23860_31_gram173_right := by decide +kernel

def box23860_31_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram173_left.bind (run row23860Orientation.signs 7 0x70323240425343514051605254b1))).map Grid.toRows)
def box23860_31_gram174_run0 : Option (Grid 12) := box23860_31_gram174_run0Rows.map Grid.ofRows
theorem box23860_31_gram174_run0_eq : (box23860_31_gram173_left.bind (run row23860Orientation.signs 7 0x70323240425343514051605254b1)) = box23860_31_gram174_run0 := by decide +kernel

theorem box23860_31_gram174_run : box23860_31_gram173_left.bind (run row23860Orientation.signs 7 0x70323240425343514051605254b1) = box23860_31_gram174_run0 :=
  box23860_31_gram174_run0_eq

def box23860_31_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram174_run0 0 0 0 5 (184173978398208) false).map Grid.toRows)
def box23860_31_gram174_left : Option (Grid 12) := box23860_31_gram174_leftRows.map Grid.ofRows
theorem box23860_31_gram174_left_eq : splitChild? row23860Orientation.signs box23860_31_gram174_run0 0 0 0 5 (184173978398208) false = box23860_31_gram174_left := by decide +kernel

def box23860_31_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram174_run0 0 0 0 5 (184173978398208) true).map Grid.toRows)
def box23860_31_gram174_right : Option (Grid 12) := box23860_31_gram174_rightRows.map Grid.ofRows
theorem box23860_31_gram174_right_eq : splitChild? row23860Orientation.signs box23860_31_gram174_run0 0 0 0 5 (184173978398208) true = box23860_31_gram174_right := by decide +kernel

def box23860_31_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram162_right.bind (run row23860Orientation.signs 9 0x431095b6a5b44051654161b061b554b1b051))).map Grid.toRows)
def box23860_31_gram192_run0 : Option (Grid 12) := box23860_31_gram192_run0Rows.map Grid.ofRows
theorem box23860_31_gram192_run0_eq : (box23860_31_gram162_right.bind (run row23860Orientation.signs 9 0x431095b6a5b44051654161b061b554b1b051)) = box23860_31_gram192_run0 := by decide +kernel

theorem box23860_31_gram192_run : box23860_31_gram162_right.bind (run row23860Orientation.signs 9 0x431095b6a5b44051654161b061b554b1b051) = box23860_31_gram192_run0 :=
  box23860_31_gram192_run0_eq

def box23860_31_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram192_run0 0 0 0 5 (179069002547962) false).map Grid.toRows)
def box23860_31_gram192_left : Option (Grid 12) := box23860_31_gram192_leftRows.map Grid.ofRows
theorem box23860_31_gram192_left_eq : splitChild? row23860Orientation.signs box23860_31_gram192_run0 0 0 0 5 (179069002547962) false = box23860_31_gram192_left := by decide +kernel

def box23860_31_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram192_run0 0 0 0 5 (179069002547962) true).map Grid.toRows)
def box23860_31_gram192_right : Option (Grid 12) := box23860_31_gram192_rightRows.map Grid.ofRows
theorem box23860_31_gram192_right_eq : splitChild? row23860Orientation.signs box23860_31_gram192_run0 0 0 0 5 (179069002547962) true = box23860_31_gram192_right := by decide +kernel

def box23860_31_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram161_right.bind (run row23860Orientation.signs 1 0x4350))).map Grid.toRows)
def box23860_31_gram207_run0 : Option (Grid 12) := box23860_31_gram207_run0Rows.map Grid.ofRows
theorem box23860_31_gram207_run0_eq : (box23860_31_gram161_right.bind (run row23860Orientation.signs 1 0x4350)) = box23860_31_gram207_run0 := by decide +kernel

theorem box23860_31_gram207_run : box23860_31_gram161_right.bind (run row23860Orientation.signs 1 0x4350) = box23860_31_gram207_run0 :=
  box23860_31_gram207_run0_eq

def box23860_31_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram207_run0 0 0 1 11 (104399911864936) false).map Grid.toRows)
def box23860_31_gram207_left : Option (Grid 12) := box23860_31_gram207_leftRows.map Grid.ofRows
theorem box23860_31_gram207_left_eq : splitChild? row23860Orientation.signs box23860_31_gram207_run0 0 0 1 11 (104399911864936) false = box23860_31_gram207_left := by decide +kernel

def box23860_31_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram207_run0 0 0 1 11 (104399911864936) true).map Grid.toRows)
def box23860_31_gram207_right : Option (Grid 12) := box23860_31_gram207_rightRows.map Grid.ofRows
theorem box23860_31_gram207_right_eq : splitChild? row23860Orientation.signs box23860_31_gram207_run0 0 0 1 11 (104399911864936) true = box23860_31_gram207_right := by decide +kernel

def box23860_31_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram207_left.bind (run row23860Orientation.signs 1 0xa5b4))).map Grid.toRows)
def box23860_31_gram208_run0 : Option (Grid 12) := box23860_31_gram208_run0Rows.map Grid.ofRows
theorem box23860_31_gram208_run0_eq : (box23860_31_gram207_left.bind (run row23860Orientation.signs 1 0xa5b4)) = box23860_31_gram208_run0 := by decide +kernel

theorem box23860_31_gram208_run : box23860_31_gram207_left.bind (run row23860Orientation.signs 1 0xa5b4) = box23860_31_gram208_run0 :=
  box23860_31_gram208_run0_eq

def box23860_31_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram208_run0 0 0 0 5 (199488905948946) false).map Grid.toRows)
def box23860_31_gram208_left : Option (Grid 12) := box23860_31_gram208_leftRows.map Grid.ofRows
theorem box23860_31_gram208_left_eq : splitChild? row23860Orientation.signs box23860_31_gram208_run0 0 0 0 5 (199488905948946) false = box23860_31_gram208_left := by decide +kernel

def box23860_31_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram208_run0 0 0 0 5 (199488905948946) true).map Grid.toRows)
def box23860_31_gram208_right : Option (Grid 12) := box23860_31_gram208_rightRows.map Grid.ofRows
theorem box23860_31_gram208_right_eq : splitChild? row23860Orientation.signs box23860_31_gram208_run0 0 0 0 5 (199488905948946) true = box23860_31_gram208_right := by decide +kernel

def box23860_31_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram208_left.bind (run row23860Orientation.signs 1 0x5310))).map Grid.toRows)
def box23860_31_gram209_run0 : Option (Grid 12) := box23860_31_gram209_run0Rows.map Grid.ofRows
theorem box23860_31_gram209_run0_eq : (box23860_31_gram208_left.bind (run row23860Orientation.signs 1 0x5310)) = box23860_31_gram209_run0 := by decide +kernel

theorem box23860_31_gram209_run : box23860_31_gram208_left.bind (run row23860Orientation.signs 1 0x5310) = box23860_31_gram209_run0 :=
  box23860_31_gram209_run0_eq

def box23860_31_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram209_run0 0 0 1 11 (99116068455154) false).map Grid.toRows)
def box23860_31_gram209_left : Option (Grid 12) := box23860_31_gram209_leftRows.map Grid.ofRows
theorem box23860_31_gram209_left_eq : splitChild? row23860Orientation.signs box23860_31_gram209_run0 0 0 1 11 (99116068455154) false = box23860_31_gram209_left := by decide +kernel

def box23860_31_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram209_run0 0 0 1 11 (99116068455154) true).map Grid.toRows)
def box23860_31_gram209_right : Option (Grid 12) := box23860_31_gram209_rightRows.map Grid.ofRows
theorem box23860_31_gram209_right_eq : splitChild? row23860Orientation.signs box23860_31_gram209_run0 0 0 1 11 (99116068455154) true = box23860_31_gram209_right := by decide +kernel

def box23860_31_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram209_left.bind (run row23860Orientation.signs 11 0x70323240425343514051954194b091b0b96054b1b051))).map Grid.toRows)
def box23860_31_gram210_run0 : Option (Grid 12) := box23860_31_gram210_run0Rows.map Grid.ofRows
theorem box23860_31_gram210_run0_eq : (box23860_31_gram209_left.bind (run row23860Orientation.signs 11 0x70323240425343514051954194b091b0b96054b1b051)) = box23860_31_gram210_run0 := by decide +kernel

theorem box23860_31_gram210_run : box23860_31_gram209_left.bind (run row23860Orientation.signs 11 0x70323240425343514051954194b091b0b96054b1b051) = box23860_31_gram210_run0 :=
  box23860_31_gram210_run0_eq

def box23860_31_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram210_run0 0 0 0 5 (194383930098700) false).map Grid.toRows)
def box23860_31_gram210_left : Option (Grid 12) := box23860_31_gram210_leftRows.map Grid.ofRows
theorem box23860_31_gram210_left_eq : splitChild? row23860Orientation.signs box23860_31_gram210_run0 0 0 0 5 (194383930098700) false = box23860_31_gram210_left := by decide +kernel

def box23860_31_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram210_run0 0 0 0 5 (194383930098700) true).map Grid.toRows)
def box23860_31_gram210_right : Option (Grid 12) := box23860_31_gram210_rightRows.map Grid.ofRows
theorem box23860_31_gram210_right_eq : splitChild? row23860Orientation.signs box23860_31_gram210_run0 0 0 0 5 (194383930098700) true = box23860_31_gram210_right := by decide +kernel

def box23860_31_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram209_right.bind (run row23860Orientation.signs 6 0x7032324042534351405154b1))).map Grid.toRows)
def box23860_31_gram225_run0 : Option (Grid 12) := box23860_31_gram225_run0Rows.map Grid.ofRows
theorem box23860_31_gram225_run0_eq : (box23860_31_gram209_right.bind (run row23860Orientation.signs 6 0x7032324042534351405154b1)) = box23860_31_gram225_run0 := by decide +kernel

theorem box23860_31_gram225_run : box23860_31_gram209_right.bind (run row23860Orientation.signs 6 0x7032324042534351405154b1) = box23860_31_gram225_run0 :=
  box23860_31_gram225_run0_eq

def box23860_31_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram225_run0 0 0 0 5 (194383930098700) false).map Grid.toRows)
def box23860_31_gram225_left : Option (Grid 12) := box23860_31_gram225_leftRows.map Grid.ofRows
theorem box23860_31_gram225_left_eq : splitChild? row23860Orientation.signs box23860_31_gram225_run0 0 0 0 5 (194383930098700) false = box23860_31_gram225_left := by decide +kernel

def box23860_31_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram225_run0 0 0 0 5 (194383930098700) true).map Grid.toRows)
def box23860_31_gram225_right : Option (Grid 12) := box23860_31_gram225_rightRows.map Grid.ofRows
theorem box23860_31_gram225_right_eq : splitChild? row23860Orientation.signs box23860_31_gram225_run0 0 0 0 5 (194383930098700) true = box23860_31_gram225_right := by decide +kernel

def box23860_31_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram208_right.bind (run row23860Orientation.signs 3 0x61b595305310))).map Grid.toRows)
def box23860_31_gram240_run0 : Option (Grid 12) := box23860_31_gram240_run0Rows.map Grid.ofRows
theorem box23860_31_gram240_run0_eq : (box23860_31_gram208_right.bind (run row23860Orientation.signs 3 0x61b595305310)) = box23860_31_gram240_run0 := by decide +kernel

theorem box23860_31_gram240_run : box23860_31_gram208_right.bind (run row23860Orientation.signs 3 0x61b595305310) = box23860_31_gram240_run0 :=
  box23860_31_gram240_run0_eq

def box23860_31_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram240_run0 0 0 1 11 (99116068455154) false).map Grid.toRows)
def box23860_31_gram240_left : Option (Grid 12) := box23860_31_gram240_leftRows.map Grid.ofRows
theorem box23860_31_gram240_left_eq : splitChild? row23860Orientation.signs box23860_31_gram240_run0 0 0 1 11 (99116068455154) false = box23860_31_gram240_left := by decide +kernel

def box23860_31_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram240_run0 0 0 1 11 (99116068455154) true).map Grid.toRows)
def box23860_31_gram240_right : Option (Grid 12) := box23860_31_gram240_rightRows.map Grid.ofRows
theorem box23860_31_gram240_right_eq : splitChild? row23860Orientation.signs box23860_31_gram240_run0 0 0 1 11 (99116068455154) true = box23860_31_gram240_right := by decide +kernel

def box23860_31_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram240_left.bind (run row23860Orientation.signs 5 0x703291b0b96054b1b051))).map Grid.toRows)
def box23860_31_gram241_run0 : Option (Grid 12) := box23860_31_gram241_run0Rows.map Grid.ofRows
theorem box23860_31_gram241_run0_eq : (box23860_31_gram240_left.bind (run row23860Orientation.signs 5 0x703291b0b96054b1b051)) = box23860_31_gram241_run0 := by decide +kernel

theorem box23860_31_gram241_run : box23860_31_gram240_left.bind (run row23860Orientation.signs 5 0x703291b0b96054b1b051) = box23860_31_gram241_run0 :=
  box23860_31_gram241_run0_eq

def box23860_31_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram241_run0 0 0 0 5 (204593881799192) false).map Grid.toRows)
def box23860_31_gram241_left : Option (Grid 12) := box23860_31_gram241_leftRows.map Grid.ofRows
theorem box23860_31_gram241_left_eq : splitChild? row23860Orientation.signs box23860_31_gram241_run0 0 0 0 5 (204593881799192) false = box23860_31_gram241_left := by decide +kernel

def box23860_31_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram241_run0 0 0 0 5 (204593881799192) true).map Grid.toRows)
def box23860_31_gram241_right : Option (Grid 12) := box23860_31_gram241_rightRows.map Grid.ofRows
theorem box23860_31_gram241_right_eq : splitChild? row23860Orientation.signs box23860_31_gram241_run0 0 0 0 5 (204593881799192) true = box23860_31_gram241_right := by decide +kernel

def box23860_31_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram240_right.bind (run row23860Orientation.signs 9 0x703291b0b960324042534351405154b1b051))).map Grid.toRows)
def box23860_31_gram252_run0 : Option (Grid 12) := box23860_31_gram252_run0Rows.map Grid.ofRows
theorem box23860_31_gram252_run0_eq : (box23860_31_gram240_right.bind (run row23860Orientation.signs 9 0x703291b0b960324042534351405154b1b051)) = box23860_31_gram252_run0 := by decide +kernel

theorem box23860_31_gram252_run : box23860_31_gram240_right.bind (run row23860Orientation.signs 9 0x703291b0b960324042534351405154b1b051) = box23860_31_gram252_run0 :=
  box23860_31_gram252_run0_eq

def box23860_31_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram252_run0 0 0 0 5 (204593881799192) false).map Grid.toRows)
def box23860_31_gram252_left : Option (Grid 12) := box23860_31_gram252_leftRows.map Grid.ofRows
theorem box23860_31_gram252_left_eq : splitChild? row23860Orientation.signs box23860_31_gram252_run0 0 0 0 5 (204593881799192) false = box23860_31_gram252_left := by decide +kernel

def box23860_31_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram252_run0 0 0 0 5 (204593881799192) true).map Grid.toRows)
def box23860_31_gram252_right : Option (Grid 12) := box23860_31_gram252_rightRows.map Grid.ofRows
theorem box23860_31_gram252_right_eq : splitChild? row23860Orientation.signs box23860_31_gram252_run0 0 0 0 5 (204593881799192) true = box23860_31_gram252_right := by decide +kernel

def box23860_31_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram207_right.bind (run row23860Orientation.signs 2 0xa5b461b5))).map Grid.toRows)
def box23860_31_gram267_run0 : Option (Grid 12) := box23860_31_gram267_run0Rows.map Grid.ofRows
theorem box23860_31_gram267_run0_eq : (box23860_31_gram207_right.bind (run row23860Orientation.signs 2 0xa5b461b5)) = box23860_31_gram267_run0 := by decide +kernel

theorem box23860_31_gram267_run : box23860_31_gram207_right.bind (run row23860Orientation.signs 2 0xa5b461b5) = box23860_31_gram267_run0 :=
  box23860_31_gram267_run0_eq

def box23860_31_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram267_run0 0 0 0 5 (199488905948946) false).map Grid.toRows)
def box23860_31_gram267_left : Option (Grid 12) := box23860_31_gram267_leftRows.map Grid.ofRows
theorem box23860_31_gram267_left_eq : splitChild? row23860Orientation.signs box23860_31_gram267_run0 0 0 0 5 (199488905948946) false = box23860_31_gram267_left := by decide +kernel

def box23860_31_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram267_run0 0 0 0 5 (199488905948946) true).map Grid.toRows)
def box23860_31_gram267_right : Option (Grid 12) := box23860_31_gram267_rightRows.map Grid.ofRows
theorem box23860_31_gram267_right_eq : splitChild? row23860Orientation.signs box23860_31_gram267_run0 0 0 0 5 (199488905948946) true = box23860_31_gram267_right := by decide +kernel

def box23860_31_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram267_left.bind (run row23860Orientation.signs 6 0x6052654161b07385b0515310))).map Grid.toRows)
def box23860_31_gram268_run0 : Option (Grid 12) := box23860_31_gram268_run0Rows.map Grid.ofRows
theorem box23860_31_gram268_run0_eq : (box23860_31_gram267_left.bind (run row23860Orientation.signs 6 0x6052654161b07385b0515310)) = box23860_31_gram268_run0 := by decide +kernel

theorem box23860_31_gram268_run : box23860_31_gram267_left.bind (run row23860Orientation.signs 6 0x6052654161b07385b0515310) = box23860_31_gram268_run0 :=
  box23860_31_gram268_run0_eq

def box23860_31_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram268_run0 0 0 1 11 (109683755274718) false).map Grid.toRows)
def box23860_31_gram268_left : Option (Grid 12) := box23860_31_gram268_leftRows.map Grid.ofRows
theorem box23860_31_gram268_left_eq : splitChild? row23860Orientation.signs box23860_31_gram268_run0 0 0 1 11 (109683755274718) false = box23860_31_gram268_left := by decide +kernel

def box23860_31_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram268_run0 0 0 1 11 (109683755274718) true).map Grid.toRows)
def box23860_31_gram268_right : Option (Grid 12) := box23860_31_gram268_rightRows.map Grid.ofRows
theorem box23860_31_gram268_right_eq : splitChild? row23860Orientation.signs box23860_31_gram268_run0 0 0 1 11 (109683755274718) true = box23860_31_gram268_right := by decide +kernel

def box23860_31_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram268_left.bind (run row23860Orientation.signs 10 0x7032954194b0b960324042534351405154b1b051))).map Grid.toRows)
def box23860_31_gram269_run0 : Option (Grid 12) := box23860_31_gram269_run0Rows.map Grid.ofRows
theorem box23860_31_gram269_run0_eq : (box23860_31_gram268_left.bind (run row23860Orientation.signs 10 0x7032954194b0b960324042534351405154b1b051)) = box23860_31_gram269_run0 := by decide +kernel

theorem box23860_31_gram269_run : box23860_31_gram268_left.bind (run row23860Orientation.signs 10 0x7032954194b0b960324042534351405154b1b051) = box23860_31_gram269_run0 :=
  box23860_31_gram269_run0_eq

def box23860_31_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram269_run0 0 0 0 5 (194383930098700) false).map Grid.toRows)
def box23860_31_gram269_left : Option (Grid 12) := box23860_31_gram269_leftRows.map Grid.ofRows
theorem box23860_31_gram269_left_eq : splitChild? row23860Orientation.signs box23860_31_gram269_run0 0 0 0 5 (194383930098700) false = box23860_31_gram269_left := by decide +kernel

def box23860_31_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram269_run0 0 0 0 5 (194383930098700) true).map Grid.toRows)
def box23860_31_gram269_right : Option (Grid 12) := box23860_31_gram269_rightRows.map Grid.ofRows
theorem box23860_31_gram269_right_eq : splitChild? row23860Orientation.signs box23860_31_gram269_run0 0 0 0 5 (194383930098700) true = box23860_31_gram269_right := by decide +kernel

def box23860_31_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram267_right.bind (run row23860Orientation.signs 1 0x5310))).map Grid.toRows)
def box23860_31_gram285_run0 : Option (Grid 12) := box23860_31_gram285_run0Rows.map Grid.ofRows
theorem box23860_31_gram285_run0_eq : (box23860_31_gram267_right.bind (run row23860Orientation.signs 1 0x5310)) = box23860_31_gram285_run0 := by decide +kernel

theorem box23860_31_gram285_run : box23860_31_gram267_right.bind (run row23860Orientation.signs 1 0x5310) = box23860_31_gram285_run0 :=
  box23860_31_gram285_run0_eq

def box23860_31_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram285_run0 0 0 1 11 (109683755274718) false).map Grid.toRows)
def box23860_31_gram285_left : Option (Grid 12) := box23860_31_gram285_leftRows.map Grid.ofRows
theorem box23860_31_gram285_left_eq : splitChild? row23860Orientation.signs box23860_31_gram285_run0 0 0 1 11 (109683755274718) false = box23860_31_gram285_left := by decide +kernel

def box23860_31_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram285_run0 0 0 1 11 (109683755274718) true).map Grid.toRows)
def box23860_31_gram285_right : Option (Grid 12) := box23860_31_gram285_rightRows.map Grid.ofRows
theorem box23860_31_gram285_right_eq : splitChild? row23860Orientation.signs box23860_31_gram285_run0 0 0 1 11 (109683755274718) true = box23860_31_gram285_right := by decide +kernel

def box23860_31_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram285_left.bind (run row23860Orientation.signs 14 0x70323240738582534253435140519541654194b091b061b0b960b051))).map Grid.toRows)
def box23860_31_gram286_run0 : Option (Grid 12) := box23860_31_gram286_run0Rows.map Grid.ofRows
theorem box23860_31_gram286_run0_eq : (box23860_31_gram285_left.bind (run row23860Orientation.signs 14 0x70323240738582534253435140519541654194b091b061b0b960b051)) = box23860_31_gram286_run0 := by decide +kernel

theorem box23860_31_gram286_run : box23860_31_gram285_left.bind (run row23860Orientation.signs 14 0x70323240738582534253435140519541654194b091b061b0b960b051) = box23860_31_gram286_run0 :=
  box23860_31_gram286_run0_eq

def box23860_31_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram286_run0 0 0 0 5 (204593881799192) false).map Grid.toRows)
def box23860_31_gram286_left : Option (Grid 12) := box23860_31_gram286_leftRows.map Grid.ofRows
theorem box23860_31_gram286_left_eq : splitChild? row23860Orientation.signs box23860_31_gram286_run0 0 0 0 5 (204593881799192) false = box23860_31_gram286_left := by decide +kernel

def box23860_31_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram286_run0 0 0 0 5 (204593881799192) true).map Grid.toRows)
def box23860_31_gram286_right : Option (Grid 12) := box23860_31_gram286_rightRows.map Grid.ofRows
theorem box23860_31_gram286_right_eq : splitChild? row23860Orientation.signs box23860_31_gram286_run0 0 0 0 5 (204593881799192) true = box23860_31_gram286_right := by decide +kernel

def box23860_31_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram285_right.bind (run row23860Orientation.signs 12 0x82537032954194b091b0b960324042534351405154b1b051))).map Grid.toRows)
def box23860_31_gram301_run0 : Option (Grid 12) := box23860_31_gram301_run0Rows.map Grid.ofRows
theorem box23860_31_gram301_run0_eq : (box23860_31_gram285_right.bind (run row23860Orientation.signs 12 0x82537032954194b091b0b960324042534351405154b1b051)) = box23860_31_gram301_run0 := by decide +kernel

theorem box23860_31_gram301_run : box23860_31_gram285_right.bind (run row23860Orientation.signs 12 0x82537032954194b091b0b960324042534351405154b1b051) = box23860_31_gram301_run0 :=
  box23860_31_gram301_run0_eq

def box23860_31_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram301_run0 0 0 0 5 (204593881799192) false).map Grid.toRows)
def box23860_31_gram301_left : Option (Grid 12) := box23860_31_gram301_leftRows.map Grid.ofRows
theorem box23860_31_gram301_left_eq : splitChild? row23860Orientation.signs box23860_31_gram301_run0 0 0 0 5 (204593881799192) false = box23860_31_gram301_left := by decide +kernel

def box23860_31_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram301_run0 0 0 0 5 (204593881799192) true).map Grid.toRows)
def box23860_31_gram301_right : Option (Grid 12) := box23860_31_gram301_rightRows.map Grid.ofRows
theorem box23860_31_gram301_right_eq : splitChild? row23860Orientation.signs box23860_31_gram301_run0 0 0 0 5 (204593881799192) true = box23860_31_gram301_right := by decide +kernel

def box23860_31_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram0_right.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box23860_31_gram314_run0 : Option (Grid 12) := box23860_31_gram314_run0Rows.map Grid.ofRows
theorem box23860_31_gram314_run0_eq : (box23860_31_gram0_right.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box23860_31_gram314_run0 := by decide +kernel

theorem box23860_31_gram314_run : box23860_31_gram0_right.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box23860_31_gram314_run0 :=
  box23860_31_gram314_run0_eq

def box23860_31_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram314_run0 0 0 1 11 (157238345962755) false).map Grid.toRows)
def box23860_31_gram314_left : Option (Grid 12) := box23860_31_gram314_leftRows.map Grid.ofRows
theorem box23860_31_gram314_left_eq : splitChild? row23860Orientation.signs box23860_31_gram314_run0 0 0 1 11 (157238345962755) false = box23860_31_gram314_left := by decide +kernel

def box23860_31_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram314_run0 0 0 1 11 (157238345962755) true).map Grid.toRows)
def box23860_31_gram314_right : Option (Grid 12) := box23860_31_gram314_rightRows.map Grid.ofRows
theorem box23860_31_gram314_right_eq : splitChild? row23860Orientation.signs box23860_31_gram314_run0 0 0 1 11 (157238345962755) true = box23860_31_gram314_right := by decide +kernel

theorem box23860_31_gram315_run : box23860_31_gram314_left.bind (run row23860Orientation.signs 0 0x0) = box23860_31_gram314_left :=
  run_from_zero row23860Orientation.signs 0 box23860_31_gram314_left

def box23860_31_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram314_left 0 0 0 5 (168859050847470) false).map Grid.toRows)
def box23860_31_gram315_left : Option (Grid 12) := box23860_31_gram315_leftRows.map Grid.ofRows
theorem box23860_31_gram315_left_eq : splitChild? row23860Orientation.signs box23860_31_gram314_left 0 0 0 5 (168859050847470) false = box23860_31_gram315_left := by decide +kernel

def box23860_31_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram314_left 0 0 0 5 (168859050847470) true).map Grid.toRows)
def box23860_31_gram315_right : Option (Grid 12) := box23860_31_gram315_rightRows.map Grid.ofRows
theorem box23860_31_gram315_right_eq : splitChild? row23860Orientation.signs box23860_31_gram314_left 0 0 0 5 (168859050847470) true = box23860_31_gram315_right := by decide +kernel

theorem box23860_31_gram317_run : box23860_31_gram315_right.bind (run row23860Orientation.signs 0 0x0) = box23860_31_gram315_right :=
  run_from_zero row23860Orientation.signs 0 box23860_31_gram315_right

def box23860_31_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram315_right 0 0 1 11 (136102972323627) false).map Grid.toRows)
def box23860_31_gram317_left : Option (Grid 12) := box23860_31_gram317_leftRows.map Grid.ofRows
theorem box23860_31_gram317_left_eq : splitChild? row23860Orientation.signs box23860_31_gram315_right 0 0 1 11 (136102972323627) false = box23860_31_gram317_left := by decide +kernel

def box23860_31_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram315_right 0 0 1 11 (136102972323627) true).map Grid.toRows)
def box23860_31_gram317_right : Option (Grid 12) := box23860_31_gram317_rightRows.map Grid.ofRows
theorem box23860_31_gram317_right_eq : splitChild? row23860Orientation.signs box23860_31_gram315_right 0 0 1 11 (136102972323627) true = box23860_31_gram317_right := by decide +kernel

def box23860_31_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram317_left.bind (run row23860Orientation.signs 3 0x61b5654054b1))).map Grid.toRows)
def box23860_31_gram318_run0 : Option (Grid 12) := box23860_31_gram318_run0Rows.map Grid.ofRows
theorem box23860_31_gram318_run0_eq : (box23860_31_gram317_left.bind (run row23860Orientation.signs 3 0x61b5654054b1)) = box23860_31_gram318_run0 := by decide +kernel

theorem box23860_31_gram318_run : box23860_31_gram317_left.bind (run row23860Orientation.signs 3 0x61b5654054b1) = box23860_31_gram318_run0 :=
  box23860_31_gram318_run0_eq

def box23860_31_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram318_run0 0 0 0 5 (189278954248454) false).map Grid.toRows)
def box23860_31_gram318_left : Option (Grid 12) := box23860_31_gram318_leftRows.map Grid.ofRows
theorem box23860_31_gram318_left_eq : splitChild? row23860Orientation.signs box23860_31_gram318_run0 0 0 0 5 (189278954248454) false = box23860_31_gram318_left := by decide +kernel

def box23860_31_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram318_run0 0 0 0 5 (189278954248454) true).map Grid.toRows)
def box23860_31_gram318_right : Option (Grid 12) := box23860_31_gram318_rightRows.map Grid.ofRows
theorem box23860_31_gram318_right_eq : splitChild? row23860Orientation.signs box23860_31_gram318_run0 0 0 0 5 (189278954248454) true = box23860_31_gram318_right := by decide +kernel

def box23860_31_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram318_right.bind (run row23860Orientation.signs 2 0x73855310))).map Grid.toRows)
def box23860_31_gram328_run0 : Option (Grid 12) := box23860_31_gram328_run0Rows.map Grid.ofRows
theorem box23860_31_gram328_run0_eq : (box23860_31_gram318_right.bind (run row23860Orientation.signs 2 0x73855310)) = box23860_31_gram328_run0 := by decide +kernel

theorem box23860_31_gram328_run : box23860_31_gram318_right.bind (run row23860Orientation.signs 2 0x73855310) = box23860_31_gram328_run0 :=
  box23860_31_gram328_run0_eq

def box23860_31_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram328_run0 0 0 1 11 (125535285504063) false).map Grid.toRows)
def box23860_31_gram328_left : Option (Grid 12) := box23860_31_gram328_leftRows.map Grid.ofRows
theorem box23860_31_gram328_left_eq : splitChild? row23860Orientation.signs box23860_31_gram328_run0 0 0 1 11 (125535285504063) false = box23860_31_gram328_left := by decide +kernel

def box23860_31_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram328_run0 0 0 1 11 (125535285504063) true).map Grid.toRows)
def box23860_31_gram328_right : Option (Grid 12) := box23860_31_gram328_rightRows.map Grid.ofRows
theorem box23860_31_gram328_right_eq : splitChild? row23860Orientation.signs box23860_31_gram328_run0 0 0 1 11 (125535285504063) true = box23860_31_gram328_right := by decide +kernel

def box23860_31_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram328_left.bind (run row23860Orientation.signs 2 0xa5b454b1))).map Grid.toRows)
def box23860_31_gram329_run0 : Option (Grid 12) := box23860_31_gram329_run0Rows.map Grid.ofRows
theorem box23860_31_gram329_run0_eq : (box23860_31_gram328_left.bind (run row23860Orientation.signs 2 0xa5b454b1)) = box23860_31_gram329_run0 := by decide +kernel

theorem box23860_31_gram329_run : box23860_31_gram328_left.bind (run row23860Orientation.signs 2 0xa5b454b1) = box23860_31_gram329_run0 :=
  box23860_31_gram329_run0_eq

def box23860_31_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram329_run0 0 0 0 5 (199488905948946) false).map Grid.toRows)
def box23860_31_gram329_left : Option (Grid 12) := box23860_31_gram329_leftRows.map Grid.ofRows
theorem box23860_31_gram329_left_eq : splitChild? row23860Orientation.signs box23860_31_gram329_run0 0 0 0 5 (199488905948946) false = box23860_31_gram329_left := by decide +kernel

def box23860_31_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram329_run0 0 0 0 5 (199488905948946) true).map Grid.toRows)
def box23860_31_gram329_right : Option (Grid 12) := box23860_31_gram329_rightRows.map Grid.ofRows
theorem box23860_31_gram329_right_eq : splitChild? row23860Orientation.signs box23860_31_gram329_run0 0 0 0 5 (199488905948946) true = box23860_31_gram329_right := by decide +kernel

def box23860_31_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram329_left.bind (run row23860Orientation.signs 18 0xa372a243a37264b07120321073854253a243a372703243514251b0514051325021505310))).map Grid.toRows)
def box23860_31_gram330_run0 : Option (Grid 12) := box23860_31_gram330_run0Rows.map Grid.ofRows
theorem box23860_31_gram330_run0_eq : (box23860_31_gram329_left.bind (run row23860Orientation.signs 18 0xa372a243a37264b07120321073854253a243a372703243514251b0514051325021505310)) = box23860_31_gram330_run0 := by decide +kernel

theorem box23860_31_gram330_run : box23860_31_gram329_left.bind (run row23860Orientation.signs 18 0xa372a243a37264b07120321073854253a243a372703243514251b0514051325021505310) = box23860_31_gram330_run0 :=
  box23860_31_gram330_run0_eq

def box23860_31_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram330_run0 0 0 1 11 (120251442094281) false).map Grid.toRows)
def box23860_31_gram330_left : Option (Grid 12) := box23860_31_gram330_leftRows.map Grid.ofRows
theorem box23860_31_gram330_left_eq : splitChild? row23860Orientation.signs box23860_31_gram330_run0 0 0 1 11 (120251442094281) false = box23860_31_gram330_left := by decide +kernel

def box23860_31_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram330_run0 0 0 1 11 (120251442094281) true).map Grid.toRows)
def box23860_31_gram330_right : Option (Grid 12) := box23860_31_gram330_rightRows.map Grid.ofRows
theorem box23860_31_gram330_right_eq : splitChild? row23860Orientation.signs box23860_31_gram330_run0 0 0 1 11 (120251442094281) true = box23860_31_gram330_right := by decide +kernel

def box23860_31_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram329_right.bind (run row23860Orientation.signs 3 0x845343515310))).map Grid.toRows)
def box23860_31_gram337_run0 : Option (Grid 12) := box23860_31_gram337_run0Rows.map Grid.ofRows
theorem box23860_31_gram337_run0_eq : (box23860_31_gram329_right.bind (run row23860Orientation.signs 3 0x845343515310)) = box23860_31_gram337_run0 := by decide +kernel

theorem box23860_31_gram337_run : box23860_31_gram329_right.bind (run row23860Orientation.signs 3 0x845343515310) = box23860_31_gram337_run0 :=
  box23860_31_gram337_run0_eq

def box23860_31_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram337_run0 0 0 1 11 (120251442094281) false).map Grid.toRows)
def box23860_31_gram337_left : Option (Grid 12) := box23860_31_gram337_leftRows.map Grid.ofRows
theorem box23860_31_gram337_left_eq : splitChild? row23860Orientation.signs box23860_31_gram337_run0 0 0 1 11 (120251442094281) false = box23860_31_gram337_left := by decide +kernel

def box23860_31_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram337_run0 0 0 1 11 (120251442094281) true).map Grid.toRows)
def box23860_31_gram337_right : Option (Grid 12) := box23860_31_gram337_rightRows.map Grid.ofRows
theorem box23860_31_gram337_right_eq : splitChild? row23860Orientation.signs box23860_31_gram337_run0 0 0 1 11 (120251442094281) true = box23860_31_gram337_right := by decide +kernel

def box23860_31_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram337_left.bind (run row23860Orientation.signs 5 0x703232404051425354b1))).map Grid.toRows)
def box23860_31_gram338_run0 : Option (Grid 12) := box23860_31_gram338_run0Rows.map Grid.ofRows
theorem box23860_31_gram338_run0_eq : (box23860_31_gram337_left.bind (run row23860Orientation.signs 5 0x703232404051425354b1)) = box23860_31_gram338_run0 := by decide +kernel

theorem box23860_31_gram338_run : box23860_31_gram337_left.bind (run row23860Orientation.signs 5 0x703232404051425354b1) = box23860_31_gram338_run0 :=
  box23860_31_gram338_run0_eq

def box23860_31_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram338_run0 0 0 0 5 (204593881799192) false).map Grid.toRows)
def box23860_31_gram338_left : Option (Grid 12) := box23860_31_gram338_leftRows.map Grid.ofRows
theorem box23860_31_gram338_left_eq : splitChild? row23860Orientation.signs box23860_31_gram338_run0 0 0 0 5 (204593881799192) false = box23860_31_gram338_left := by decide +kernel

def box23860_31_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram338_run0 0 0 0 5 (204593881799192) true).map Grid.toRows)
def box23860_31_gram338_right : Option (Grid 12) := box23860_31_gram338_rightRows.map Grid.ofRows
theorem box23860_31_gram338_right_eq : splitChild? row23860Orientation.signs box23860_31_gram338_run0 0 0 0 5 (204593881799192) true = box23860_31_gram338_right := by decide +kernel

def box23860_31_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_31_gram328_right.bind (run row23860Orientation.signs 8 0xa243a3724253435161b061b554b1b051))).map Grid.toRows)
def box23860_31_gram350_run0 : Option (Grid 12) := box23860_31_gram350_run0Rows.map Grid.ofRows
theorem box23860_31_gram350_run0_eq : (box23860_31_gram328_right.bind (run row23860Orientation.signs 8 0xa243a3724253435161b061b554b1b051)) = box23860_31_gram350_run0 := by decide +kernel

theorem box23860_31_gram350_run : box23860_31_gram328_right.bind (run row23860Orientation.signs 8 0xa243a3724253435161b061b554b1b051) = box23860_31_gram350_run0 :=
  box23860_31_gram350_run0_eq

def box23860_31_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram350_run0 0 0 0 5 (199488905948946) false).map Grid.toRows)
def box23860_31_gram350_left : Option (Grid 12) := box23860_31_gram350_leftRows.map Grid.ofRows
theorem box23860_31_gram350_left_eq : splitChild? row23860Orientation.signs box23860_31_gram350_run0 0 0 0 5 (199488905948946) false = box23860_31_gram350_left := by decide +kernel

def box23860_31_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_31_gram350_run0 0 0 0 5 (199488905948946) true).map Grid.toRows)
def box23860_31_gram350_right : Option (Grid 12) := box23860_31_gram350_rightRows.map Grid.ofRows
theorem box23860_31_gram350_right_eq : splitChild? row23860Orientation.signs box23860_31_gram350_run0 0 0 0 5 (199488905948946) true = box23860_31_gram350_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
