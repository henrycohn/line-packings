module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23860 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23860_25_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23860Pattern row23860Cuts (208405831975173, 208590549928640)))).map Grid.toRows)
def box23860_25_start : Option (Grid 12) := box23860_25_startRows.map Grid.ofRows
theorem box23860_25_start_eq : (some (angleStart row23860Pattern row23860Cuts (208405831975173, 208590549928640))) = box23860_25_start := by decide +kernel

def box23860_25_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_25_start.bind (run row23860Orientation.signs 4 0x2153213032102153))).map Grid.toRows)
def box23860_25_gram0_run0 : Option (Grid 12) := box23860_25_gram0_run0Rows.map Grid.ofRows
theorem box23860_25_gram0_run0_eq : (box23860_25_start.bind (run row23860Orientation.signs 4 0x2153213032102153)) = box23860_25_gram0_run0 := by decide +kernel

theorem box23860_25_gram0_run : box23860_25_start.bind (run row23860Orientation.signs 4 0x2153213032102153) = box23860_25_gram0_run0 :=
  box23860_25_gram0_run0_eq

def box23860_25_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram0_run0 0 0 1 11 (114770821545398) false).map Grid.toRows)
def box23860_25_gram0_left : Option (Grid 12) := box23860_25_gram0_leftRows.map Grid.ofRows
theorem box23860_25_gram0_left_eq : splitChild? row23860Orientation.signs box23860_25_gram0_run0 0 0 1 11 (114770821545398) false = box23860_25_gram0_left := by decide +kernel

def box23860_25_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram0_run0 0 0 1 11 (114770821545398) true).map Grid.toRows)
def box23860_25_gram0_right : Option (Grid 12) := box23860_25_gram0_rightRows.map Grid.ofRows
theorem box23860_25_gram0_right_eq : splitChild? row23860Orientation.signs box23860_25_gram0_run0 0 0 1 11 (114770821545398) true = box23860_25_gram0_right := by decide +kernel

def box23860_25_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_25_gram0_left.bind (run row23860Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box23860_25_gram1_run0 : Option (Grid 12) := box23860_25_gram1_run0Rows.map Grid.ofRows
theorem box23860_25_gram1_run0_eq : (box23860_25_gram0_left.bind (run row23860Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210)) = box23860_25_gram1_run0 := by decide +kernel

theorem box23860_25_gram1_run : box23860_25_gram0_left.bind (run row23860Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210) = box23860_25_gram1_run0 :=
  box23860_25_gram1_run0_eq

def box23860_25_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram1_run0 0 0 1 11 (70952902948238) false).map Grid.toRows)
def box23860_25_gram1_left : Option (Grid 12) := box23860_25_gram1_leftRows.map Grid.ofRows
theorem box23860_25_gram1_left_eq : splitChild? row23860Orientation.signs box23860_25_gram1_run0 0 0 1 11 (70952902948238) false = box23860_25_gram1_left := by decide +kernel

def box23860_25_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram1_run0 0 0 1 11 (70952902948238) true).map Grid.toRows)
def box23860_25_gram1_right : Option (Grid 12) := box23860_25_gram1_rightRows.map Grid.ofRows
theorem box23860_25_gram1_right_eq : splitChild? row23860Orientation.signs box23860_25_gram1_run0 0 0 1 11 (70952902948238) true = box23860_25_gram1_right := by decide +kernel

theorem box23860_25_gram3_run : box23860_25_gram1_right.bind (run row23860Orientation.signs 0 0x0) = box23860_25_gram1_right :=
  run_from_zero row23860Orientation.signs 0 box23860_25_gram1_right

def box23860_25_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram1_right 0 0 0 5 (167683250327925) false).map Grid.toRows)
def box23860_25_gram3_left : Option (Grid 12) := box23860_25_gram3_leftRows.map Grid.ofRows
theorem box23860_25_gram3_left_eq : splitChild? row23860Orientation.signs box23860_25_gram1_right 0 0 0 5 (167683250327925) false = box23860_25_gram3_left := by decide +kernel

def box23860_25_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram1_right 0 0 0 5 (167683250327925) true).map Grid.toRows)
def box23860_25_gram3_right : Option (Grid 12) := box23860_25_gram3_rightRows.map Grid.ofRows
theorem box23860_25_gram3_right_eq : splitChild? row23860Orientation.signs box23860_25_gram1_right 0 0 0 5 (167683250327925) true = box23860_25_gram3_right := by decide +kernel

theorem box23860_25_gram5_run : box23860_25_gram3_right.bind (run row23860Orientation.signs 0 0x0) = box23860_25_gram3_right :=
  run_from_zero row23860Orientation.signs 0 box23860_25_gram3_right

def box23860_25_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram3_right 0 0 1 11 (92861862246818) false).map Grid.toRows)
def box23860_25_gram5_left : Option (Grid 12) := box23860_25_gram5_leftRows.map Grid.ofRows
theorem box23860_25_gram5_left_eq : splitChild? row23860Orientation.signs box23860_25_gram3_right 0 0 1 11 (92861862246818) false = box23860_25_gram5_left := by decide +kernel

def box23860_25_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram3_right 0 0 1 11 (92861862246818) true).map Grid.toRows)
def box23860_25_gram5_right : Option (Grid 12) := box23860_25_gram5_rightRows.map Grid.ofRows
theorem box23860_25_gram5_right_eq : splitChild? row23860Orientation.signs box23860_25_gram3_right 0 0 1 11 (92861862246818) true = box23860_25_gram5_right := by decide +kernel

def box23860_25_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_25_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1))).map Grid.toRows)
def box23860_25_gram6_run0 : Option (Grid 12) := box23860_25_gram6_run0Rows.map Grid.ofRows
theorem box23860_25_gram6_run0_eq : (box23860_25_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1)) = box23860_25_gram6_run0 := by decide +kernel

theorem box23860_25_gram6_run : box23860_25_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1) = box23860_25_gram6_run0 :=
  box23860_25_gram6_run0_eq

def box23860_25_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram6_run0 0 0 0 5 (188136900128282) false).map Grid.toRows)
def box23860_25_gram6_left : Option (Grid 12) := box23860_25_gram6_leftRows.map Grid.ofRows
theorem box23860_25_gram6_left_eq : splitChild? row23860Orientation.signs box23860_25_gram6_run0 0 0 0 5 (188136900128282) false = box23860_25_gram6_left := by decide +kernel

def box23860_25_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram6_run0 0 0 0 5 (188136900128282) true).map Grid.toRows)
def box23860_25_gram6_right : Option (Grid 12) := box23860_25_gram6_rightRows.map Grid.ofRows
theorem box23860_25_gram6_right_eq : splitChild? row23860Orientation.signs box23860_25_gram6_run0 0 0 0 5 (188136900128282) true = box23860_25_gram6_right := by decide +kernel

def box23860_25_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_25_gram6_left.bind (run row23860Orientation.signs 7 0xb2512130321073854251b0512150))).map Grid.toRows)
def box23860_25_gram7_run0 : Option (Grid 12) := box23860_25_gram7_run0Rows.map Grid.ofRows
theorem box23860_25_gram7_run0_eq : (box23860_25_gram6_left.bind (run row23860Orientation.signs 7 0xb2512130321073854251b0512150)) = box23860_25_gram7_run0 := by decide +kernel

theorem box23860_25_gram7_run : box23860_25_gram6_left.bind (run row23860Orientation.signs 7 0xb2512130321073854251b0512150) = box23860_25_gram7_run0 :=
  box23860_25_gram7_run0_eq

def box23860_25_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram7_run0 0 0 1 11 (81907382597528) false).map Grid.toRows)
def box23860_25_gram7_left : Option (Grid 12) := box23860_25_gram7_leftRows.map Grid.ofRows
theorem box23860_25_gram7_left_eq : splitChild? row23860Orientation.signs box23860_25_gram7_run0 0 0 1 11 (81907382597528) false = box23860_25_gram7_left := by decide +kernel

def box23860_25_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram7_run0 0 0 1 11 (81907382597528) true).map Grid.toRows)
def box23860_25_gram7_right : Option (Grid 12) := box23860_25_gram7_rightRows.map Grid.ofRows
theorem box23860_25_gram7_right_eq : splitChild? row23860Orientation.signs box23860_25_gram7_run0 0 0 1 11 (81907382597528) true = box23860_25_gram7_right := by decide +kernel

def box23860_25_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_25_gram7_left.bind (run row23860Orientation.signs 14 0x70323240425360526510431061b54051432161b054b1b051b7203210))).map Grid.toRows)
def box23860_25_gram8_run0 : Option (Grid 12) := box23860_25_gram8_run0Rows.map Grid.ofRows
theorem box23860_25_gram8_run0_eq : (box23860_25_gram7_left.bind (run row23860Orientation.signs 14 0x70323240425360526510431061b54051432161b054b1b051b7203210)) = box23860_25_gram8_run0 := by decide +kernel

theorem box23860_25_gram8_run : box23860_25_gram7_left.bind (run row23860Orientation.signs 14 0x70323240425360526510431061b54051432161b054b1b051b7203210) = box23860_25_gram8_run0 :=
  box23860_25_gram8_run0_eq

def box23860_25_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram8_run0 0 0 0 5 (177910075228103) false).map Grid.toRows)
def box23860_25_gram8_left : Option (Grid 12) := box23860_25_gram8_leftRows.map Grid.ofRows
theorem box23860_25_gram8_left_eq : splitChild? row23860Orientation.signs box23860_25_gram8_run0 0 0 0 5 (177910075228103) false = box23860_25_gram8_left := by decide +kernel

def box23860_25_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram8_run0 0 0 0 5 (177910075228103) true).map Grid.toRows)
def box23860_25_gram8_right : Option (Grid 12) := box23860_25_gram8_rightRows.map Grid.ofRows
theorem box23860_25_gram8_right_eq : splitChild? row23860Orientation.signs box23860_25_gram8_run0 0 0 0 5 (177910075228103) true = box23860_25_gram8_right := by decide +kernel

def box23860_25_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_25_gram7_right.bind (run row23860Orientation.signs 5 0x6052654161b061b5b051))).map Grid.toRows)
def box23860_25_gram25_run0 : Option (Grid 12) := box23860_25_gram25_run0Rows.map Grid.ofRows
theorem box23860_25_gram25_run0_eq : (box23860_25_gram7_right.bind (run row23860Orientation.signs 5 0x6052654161b061b5b051)) = box23860_25_gram25_run0 := by decide +kernel

theorem box23860_25_gram25_run : box23860_25_gram7_right.bind (run row23860Orientation.signs 5 0x6052654161b061b5b051) = box23860_25_gram25_run0 :=
  box23860_25_gram25_run0_eq

def box23860_25_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram25_run0 0 0 0 5 (177910075228103) false).map Grid.toRows)
def box23860_25_gram25_left : Option (Grid 12) := box23860_25_gram25_leftRows.map Grid.ofRows
theorem box23860_25_gram25_left_eq : splitChild? row23860Orientation.signs box23860_25_gram25_run0 0 0 0 5 (177910075228103) false = box23860_25_gram25_left := by decide +kernel

def box23860_25_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram25_run0 0 0 0 5 (177910075228103) true).map Grid.toRows)
def box23860_25_gram25_right : Option (Grid 12) := box23860_25_gram25_rightRows.map Grid.ofRows
theorem box23860_25_gram25_right_eq : splitChild? row23860Orientation.signs box23860_25_gram25_run0 0 0 0 5 (177910075228103) true = box23860_25_gram25_right := by decide +kernel

theorem box23860_25_gram44_run : box23860_25_gram6_right.bind (run row23860Orientation.signs 0 0x0) = box23860_25_gram6_right :=
  run_from_zero row23860Orientation.signs 0 box23860_25_gram6_right

def box23860_25_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram6_right 0 0 1 11 (81907382597528) false).map Grid.toRows)
def box23860_25_gram44_left : Option (Grid 12) := box23860_25_gram44_leftRows.map Grid.ofRows
theorem box23860_25_gram44_left_eq : splitChild? row23860Orientation.signs box23860_25_gram6_right 0 0 1 11 (81907382597528) false = box23860_25_gram44_left := by decide +kernel

def box23860_25_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram6_right 0 0 1 11 (81907382597528) true).map Grid.toRows)
def box23860_25_gram44_right : Option (Grid 12) := box23860_25_gram44_rightRows.map Grid.ofRows
theorem box23860_25_gram44_right_eq : splitChild? row23860Orientation.signs box23860_25_gram6_right 0 0 1 11 (81907382597528) true = box23860_25_gram44_right := by decide +kernel

def box23860_25_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_25_gram44_left.bind (run row23860Orientation.signs 2 0xa5b454b1))).map Grid.toRows)
def box23860_25_gram45_run0 : Option (Grid 12) := box23860_25_gram45_run0Rows.map Grid.ofRows
theorem box23860_25_gram45_run0_eq : (box23860_25_gram44_left.bind (run row23860Orientation.signs 2 0xa5b454b1)) = box23860_25_gram45_run0 := by decide +kernel

theorem box23860_25_gram45_run : box23860_25_gram44_left.bind (run row23860Orientation.signs 2 0xa5b454b1) = box23860_25_gram45_run0 :=
  box23860_25_gram45_run0_eq

def box23860_25_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram45_run0 0 0 0 5 (198363725028461) false).map Grid.toRows)
def box23860_25_gram45_left : Option (Grid 12) := box23860_25_gram45_leftRows.map Grid.ofRows
theorem box23860_25_gram45_left_eq : splitChild? row23860Orientation.signs box23860_25_gram45_run0 0 0 0 5 (198363725028461) false = box23860_25_gram45_left := by decide +kernel

def box23860_25_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram45_run0 0 0 0 5 (198363725028461) true).map Grid.toRows)
def box23860_25_gram45_right : Option (Grid 12) := box23860_25_gram45_rightRows.map Grid.ofRows
theorem box23860_25_gram45_right_eq : splitChild? row23860Orientation.signs box23860_25_gram45_run0 0 0 0 5 (198363725028461) true = box23860_25_gram45_right := by decide +kernel

def box23860_25_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_25_gram44_right.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
def box23860_25_gram58_run0 : Option (Grid 12) := box23860_25_gram58_run0Rows.map Grid.ofRows
theorem box23860_25_gram58_run0_eq : (box23860_25_gram44_right.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_25_gram58_run0 := by decide +kernel

theorem box23860_25_gram58_run : box23860_25_gram44_right.bind (run row23860Orientation.signs 1 0x54b1) = box23860_25_gram58_run0 :=
  box23860_25_gram58_run0_eq

def box23860_25_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram58_run0 0 0 0 5 (198363725028461) false).map Grid.toRows)
def box23860_25_gram58_left : Option (Grid 12) := box23860_25_gram58_leftRows.map Grid.ofRows
theorem box23860_25_gram58_left_eq : splitChild? row23860Orientation.signs box23860_25_gram58_run0 0 0 0 5 (198363725028461) false = box23860_25_gram58_left := by decide +kernel

def box23860_25_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram58_run0 0 0 0 5 (198363725028461) true).map Grid.toRows)
def box23860_25_gram58_right : Option (Grid 12) := box23860_25_gram58_rightRows.map Grid.ofRows
theorem box23860_25_gram58_right_eq : splitChild? row23860Orientation.signs box23860_25_gram58_run0 0 0 0 5 (198363725028461) true = box23860_25_gram58_right := by decide +kernel

def box23860_25_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_25_gram58_left.bind (run row23860Orientation.signs 12 0x6052a541654164b061b061b5a1434351b051405195305310))).map Grid.toRows)
def box23860_25_gram59_run0 : Option (Grid 12) := box23860_25_gram59_run0Rows.map Grid.ofRows
theorem box23860_25_gram59_run0_eq : (box23860_25_gram58_left.bind (run row23860Orientation.signs 12 0x6052a541654164b061b061b5a1434351b051405195305310)) = box23860_25_gram59_run0 := by decide +kernel

theorem box23860_25_gram59_run : box23860_25_gram58_left.bind (run row23860Orientation.signs 12 0x6052a541654164b061b061b5a1434351b051405195305310) = box23860_25_gram59_run0 :=
  box23860_25_gram59_run0_eq

def box23860_25_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram59_run0 0 0 1 11 (87384622422173) false).map Grid.toRows)
def box23860_25_gram59_left : Option (Grid 12) := box23860_25_gram59_leftRows.map Grid.ofRows
theorem box23860_25_gram59_left_eq : splitChild? row23860Orientation.signs box23860_25_gram59_run0 0 0 1 11 (87384622422173) false = box23860_25_gram59_left := by decide +kernel

def box23860_25_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram59_run0 0 0 1 11 (87384622422173) true).map Grid.toRows)
def box23860_25_gram59_right : Option (Grid 12) := box23860_25_gram59_rightRows.map Grid.ofRows
theorem box23860_25_gram59_right_eq : splitChild? row23860Orientation.signs box23860_25_gram59_run0 0 0 1 11 (87384622422173) true = box23860_25_gram59_right := by decide +kernel

def box23860_25_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_25_gram5_right.bind (run row23860Orientation.signs 1 0x4381))).map Grid.toRows)
def box23860_25_gram79_run0 : Option (Grid 12) := box23860_25_gram79_run0Rows.map Grid.ofRows
theorem box23860_25_gram79_run0_eq : (box23860_25_gram5_right.bind (run row23860Orientation.signs 1 0x4381)) = box23860_25_gram79_run0 := by decide +kernel

theorem box23860_25_gram79_run : box23860_25_gram5_right.bind (run row23860Orientation.signs 1 0x4381) = box23860_25_gram79_run0 :=
  box23860_25_gram79_run0_eq

def box23860_25_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram79_run0 0 0 0 5 (188136900128282) false).map Grid.toRows)
def box23860_25_gram79_left : Option (Grid 12) := box23860_25_gram79_leftRows.map Grid.ofRows
theorem box23860_25_gram79_left_eq : splitChild? row23860Orientation.signs box23860_25_gram79_run0 0 0 0 5 (188136900128282) false = box23860_25_gram79_left := by decide +kernel

def box23860_25_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram79_run0 0 0 0 5 (188136900128282) true).map Grid.toRows)
def box23860_25_gram79_right : Option (Grid 12) := box23860_25_gram79_rightRows.map Grid.ofRows
theorem box23860_25_gram79_right_eq : splitChild? row23860Orientation.signs box23860_25_gram79_run0 0 0 0 5 (188136900128282) true = box23860_25_gram79_right := by decide +kernel

def box23860_25_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_25_gram79_left.bind (run row23860Orientation.signs 6 0x651061b061b57385b0518051))).map Grid.toRows)
def box23860_25_gram80_run0 : Option (Grid 12) := box23860_25_gram80_run0Rows.map Grid.ofRows
theorem box23860_25_gram80_run0_eq : (box23860_25_gram79_left.bind (run row23860Orientation.signs 6 0x651061b061b57385b0518051)) = box23860_25_gram80_run0 := by decide +kernel

theorem box23860_25_gram80_run : box23860_25_gram79_left.bind (run row23860Orientation.signs 6 0x651061b061b57385b0518051) = box23860_25_gram80_run0 :=
  box23860_25_gram80_run0_eq

def box23860_25_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram80_run0 0 0 1 11 (103816341896108) false).map Grid.toRows)
def box23860_25_gram80_left : Option (Grid 12) := box23860_25_gram80_leftRows.map Grid.ofRows
theorem box23860_25_gram80_left_eq : splitChild? row23860Orientation.signs box23860_25_gram80_run0 0 0 1 11 (103816341896108) false = box23860_25_gram80_left := by decide +kernel

def box23860_25_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram80_run0 0 0 1 11 (103816341896108) true).map Grid.toRows)
def box23860_25_gram80_right : Option (Grid 12) := box23860_25_gram80_rightRows.map Grid.ofRows
theorem box23860_25_gram80_right_eq : splitChild? row23860Orientation.signs box23860_25_gram80_run0 0 0 1 11 (103816341896108) true = box23860_25_gram80_right := by decide +kernel

def box23860_25_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_25_gram80_left.bind (run row23860Orientation.signs 4 0x4310405161b554b1))).map Grid.toRows)
def box23860_25_gram81_run0 : Option (Grid 12) := box23860_25_gram81_run0Rows.map Grid.ofRows
theorem box23860_25_gram81_run0_eq : (box23860_25_gram80_left.bind (run row23860Orientation.signs 4 0x4310405161b554b1)) = box23860_25_gram81_run0 := by decide +kernel

theorem box23860_25_gram81_run : box23860_25_gram80_left.bind (run row23860Orientation.signs 4 0x4310405161b554b1) = box23860_25_gram81_run0 :=
  box23860_25_gram81_run0_eq

def box23860_25_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram81_run0 0 0 0 5 (177910075228103) false).map Grid.toRows)
def box23860_25_gram81_left : Option (Grid 12) := box23860_25_gram81_leftRows.map Grid.ofRows
theorem box23860_25_gram81_left_eq : splitChild? row23860Orientation.signs box23860_25_gram81_run0 0 0 0 5 (177910075228103) false = box23860_25_gram81_left := by decide +kernel

def box23860_25_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram81_run0 0 0 0 5 (177910075228103) true).map Grid.toRows)
def box23860_25_gram81_right : Option (Grid 12) := box23860_25_gram81_rightRows.map Grid.ofRows
theorem box23860_25_gram81_right_eq : splitChild? row23860Orientation.signs box23860_25_gram81_run0 0 0 0 5 (177910075228103) true = box23860_25_gram81_right := by decide +kernel

theorem box23860_25_gram97_run : box23860_25_gram79_right.bind (run row23860Orientation.signs 0 0x0) = box23860_25_gram79_right :=
  run_from_zero row23860Orientation.signs 0 box23860_25_gram79_right

def box23860_25_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram79_right 0 0 1 11 (103816341896108) false).map Grid.toRows)
def box23860_25_gram97_left : Option (Grid 12) := box23860_25_gram97_leftRows.map Grid.ofRows
theorem box23860_25_gram97_left_eq : splitChild? row23860Orientation.signs box23860_25_gram79_right 0 0 1 11 (103816341896108) false = box23860_25_gram97_left := by decide +kernel

def box23860_25_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram79_right 0 0 1 11 (103816341896108) true).map Grid.toRows)
def box23860_25_gram97_right : Option (Grid 12) := box23860_25_gram97_rightRows.map Grid.ofRows
theorem box23860_25_gram97_right_eq : splitChild? row23860Orientation.signs box23860_25_gram79_right 0 0 1 11 (103816341896108) true = box23860_25_gram97_right := by decide +kernel

def box23860_25_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_25_gram97_left.bind (run row23860Orientation.signs 2 0x61b554b1))).map Grid.toRows)
def box23860_25_gram98_run0 : Option (Grid 12) := box23860_25_gram98_run0Rows.map Grid.ofRows
theorem box23860_25_gram98_run0_eq : (box23860_25_gram97_left.bind (run row23860Orientation.signs 2 0x61b554b1)) = box23860_25_gram98_run0 := by decide +kernel

theorem box23860_25_gram98_run : box23860_25_gram97_left.bind (run row23860Orientation.signs 2 0x61b554b1) = box23860_25_gram98_run0 :=
  box23860_25_gram98_run0_eq

def box23860_25_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram98_run0 0 0 0 5 (198363725028461) false).map Grid.toRows)
def box23860_25_gram98_left : Option (Grid 12) := box23860_25_gram98_leftRows.map Grid.ofRows
theorem box23860_25_gram98_left_eq : splitChild? row23860Orientation.signs box23860_25_gram98_run0 0 0 0 5 (198363725028461) false = box23860_25_gram98_left := by decide +kernel

def box23860_25_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram98_run0 0 0 0 5 (198363725028461) true).map Grid.toRows)
def box23860_25_gram98_right : Option (Grid 12) := box23860_25_gram98_rightRows.map Grid.ofRows
theorem box23860_25_gram98_right_eq : splitChild? row23860Orientation.signs box23860_25_gram98_run0 0 0 0 5 (198363725028461) true = box23860_25_gram98_right := by decide +kernel

def box23860_25_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_25_gram98_right.bind (run row23860Orientation.signs 5 0xa541a143435195305310))).map Grid.toRows)
def box23860_25_gram108_run0 : Option (Grid 12) := box23860_25_gram108_run0Rows.map Grid.ofRows
theorem box23860_25_gram108_run0_eq : (box23860_25_gram98_right.bind (run row23860Orientation.signs 5 0xa541a143435195305310)) = box23860_25_gram108_run0 := by decide +kernel

theorem box23860_25_gram108_run : box23860_25_gram98_right.bind (run row23860Orientation.signs 5 0xa541a143435195305310) = box23860_25_gram108_run0 :=
  box23860_25_gram108_run0_eq

def box23860_25_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram108_run0 0 0 1 11 (98339102071463) false).map Grid.toRows)
def box23860_25_gram108_left : Option (Grid 12) := box23860_25_gram108_leftRows.map Grid.ofRows
theorem box23860_25_gram108_left_eq : splitChild? row23860Orientation.signs box23860_25_gram108_run0 0 0 1 11 (98339102071463) false = box23860_25_gram108_left := by decide +kernel

def box23860_25_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram108_run0 0 0 1 11 (98339102071463) true).map Grid.toRows)
def box23860_25_gram108_right : Option (Grid 12) := box23860_25_gram108_rightRows.map Grid.ofRows
theorem box23860_25_gram108_right_eq : splitChild? row23860Orientation.signs box23860_25_gram108_run0 0 0 1 11 (98339102071463) true = box23860_25_gram108_right := by decide +kernel

def box23860_25_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_25_gram0_right.bind (run row23860Orientation.signs 14 0x50212130321021532130321021532130321021532130321021303210))).map Grid.toRows)
def box23860_25_gram130_run0 : Option (Grid 12) := box23860_25_gram130_run0Rows.map Grid.ofRows
theorem box23860_25_gram130_run0_eq : (box23860_25_gram0_right.bind (run row23860Orientation.signs 14 0x50212130321021532130321021532130321021532130321021303210)) = box23860_25_gram130_run0 := by decide +kernel

theorem box23860_25_gram130_run : box23860_25_gram0_right.bind (run row23860Orientation.signs 14 0x50212130321021532130321021532130321021532130321021303210) = box23860_25_gram130_run0 :=
  box23860_25_gram130_run0_eq

def box23860_25_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram130_run0 0 0 1 11 (158588740142558) false).map Grid.toRows)
def box23860_25_gram130_left : Option (Grid 12) := box23860_25_gram130_leftRows.map Grid.ofRows
theorem box23860_25_gram130_left_eq : splitChild? row23860Orientation.signs box23860_25_gram130_run0 0 0 1 11 (158588740142558) false = box23860_25_gram130_left := by decide +kernel

def box23860_25_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram130_run0 0 0 1 11 (158588740142558) true).map Grid.toRows)
def box23860_25_gram130_right : Option (Grid 12) := box23860_25_gram130_rightRows.map Grid.ofRows
theorem box23860_25_gram130_right_eq : splitChild? row23860Orientation.signs box23860_25_gram130_run0 0 0 1 11 (158588740142558) true = box23860_25_gram130_right := by decide +kernel

theorem box23860_25_gram131_run : box23860_25_gram130_left.bind (run row23860Orientation.signs 0 0x0) = box23860_25_gram130_left :=
  run_from_zero row23860Orientation.signs 0 box23860_25_gram130_left

def box23860_25_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram130_left 0 0 0 5 (167683250327925) false).map Grid.toRows)
def box23860_25_gram131_left : Option (Grid 12) := box23860_25_gram131_leftRows.map Grid.ofRows
theorem box23860_25_gram131_left_eq : splitChild? row23860Orientation.signs box23860_25_gram130_left 0 0 0 5 (167683250327925) false = box23860_25_gram131_left := by decide +kernel

def box23860_25_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram130_left 0 0 0 5 (167683250327925) true).map Grid.toRows)
def box23860_25_gram131_right : Option (Grid 12) := box23860_25_gram131_rightRows.map Grid.ofRows
theorem box23860_25_gram131_right_eq : splitChild? row23860Orientation.signs box23860_25_gram130_left 0 0 0 5 (167683250327925) true = box23860_25_gram131_right := by decide +kernel

theorem box23860_25_gram133_run : box23860_25_gram131_right.bind (run row23860Orientation.signs 0 0x0) = box23860_25_gram131_right :=
  run_from_zero row23860Orientation.signs 0 box23860_25_gram131_right

def box23860_25_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram131_right 0 0 1 11 (136679780843978) false).map Grid.toRows)
def box23860_25_gram133_left : Option (Grid 12) := box23860_25_gram133_leftRows.map Grid.ofRows
theorem box23860_25_gram133_left_eq : splitChild? row23860Orientation.signs box23860_25_gram131_right 0 0 1 11 (136679780843978) false = box23860_25_gram133_left := by decide +kernel

def box23860_25_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram131_right 0 0 1 11 (136679780843978) true).map Grid.toRows)
def box23860_25_gram133_right : Option (Grid 12) := box23860_25_gram133_rightRows.map Grid.ofRows
theorem box23860_25_gram133_right_eq : splitChild? row23860Orientation.signs box23860_25_gram131_right 0 0 1 11 (136679780843978) true = box23860_25_gram133_right := by decide +kernel

def box23860_25_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_25_gram133_left.bind (run row23860Orientation.signs 3 0x61b5654054b1))).map Grid.toRows)
def box23860_25_gram134_run0 : Option (Grid 12) := box23860_25_gram134_run0Rows.map Grid.ofRows
theorem box23860_25_gram134_run0_eq : (box23860_25_gram133_left.bind (run row23860Orientation.signs 3 0x61b5654054b1)) = box23860_25_gram134_run0 := by decide +kernel

theorem box23860_25_gram134_run : box23860_25_gram133_left.bind (run row23860Orientation.signs 3 0x61b5654054b1) = box23860_25_gram134_run0 :=
  box23860_25_gram134_run0_eq

def box23860_25_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram134_run0 0 0 0 5 (188136900128282) false).map Grid.toRows)
def box23860_25_gram134_left : Option (Grid 12) := box23860_25_gram134_leftRows.map Grid.ofRows
theorem box23860_25_gram134_left_eq : splitChild? row23860Orientation.signs box23860_25_gram134_run0 0 0 0 5 (188136900128282) false = box23860_25_gram134_left := by decide +kernel

def box23860_25_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram134_run0 0 0 0 5 (188136900128282) true).map Grid.toRows)
def box23860_25_gram134_right : Option (Grid 12) := box23860_25_gram134_rightRows.map Grid.ofRows
theorem box23860_25_gram134_right_eq : splitChild? row23860Orientation.signs box23860_25_gram134_run0 0 0 0 5 (188136900128282) true = box23860_25_gram134_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
