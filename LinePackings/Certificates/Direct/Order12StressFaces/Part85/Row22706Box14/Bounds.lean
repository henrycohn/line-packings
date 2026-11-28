module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22706 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22706_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22706Pattern row22706Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box22706_14_start : Option (Grid 12) := box22706_14_startRows.map Grid.ofRows
theorem box22706_14_start_eq : (some (angleStart row22706Pattern row22706Cuts (208959985835573, 209329421742506))) = box22706_14_start := by decide +kernel

def box22706_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_start.bind (run row22706Orientation.signs 11 0x50315021213032102153857153717351325185312130))).map Grid.toRows)
def box22706_14_gram0_run0 : Option (Grid 12) := box22706_14_gram0_run0Rows.map Grid.ofRows
theorem box22706_14_gram0_run0_eq : (box22706_14_start.bind (run row22706Orientation.signs 11 0x50315021213032102153857153717351325185312130)) = box22706_14_gram0_run0 := by decide +kernel

theorem box22706_14_gram0_run : box22706_14_start.bind (run row22706Orientation.signs 11 0x50315021213032102153857153717351325185312130) = box22706_14_gram0_run0 :=
  box22706_14_gram0_run0_eq

def box22706_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram0_run0 0 0 4 5 (111806753568423) false).map Grid.toRows)
def box22706_14_gram0_left : Option (Grid 12) := box22706_14_gram0_leftRows.map Grid.ofRows
theorem box22706_14_gram0_left_eq : splitChild? row22706Orientation.signs box22706_14_gram0_run0 0 0 4 5 (111806753568423) false = box22706_14_gram0_left := by decide +kernel

def box22706_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram0_run0 0 0 4 5 (111806753568423) true).map Grid.toRows)
def box22706_14_gram0_right : Option (Grid 12) := box22706_14_gram0_rightRows.map Grid.ofRows
theorem box22706_14_gram0_right_eq : splitChild? row22706Orientation.signs box22706_14_gram0_run0 0 0 4 5 (111806753568423) true = box22706_14_gram0_right := by decide +kernel

def box22706_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram0_left.bind (run row22706Orientation.signs 11 0x21303210215321303210215321303210a27595a42153))).map Grid.toRows)
def box22706_14_gram1_run0 : Option (Grid 12) := box22706_14_gram1_run0Rows.map Grid.ofRows
theorem box22706_14_gram1_run0_eq : (box22706_14_gram0_left.bind (run row22706Orientation.signs 11 0x21303210215321303210215321303210a27595a42153)) = box22706_14_gram1_run0 := by decide +kernel

theorem box22706_14_gram1_run : box22706_14_gram0_left.bind (run row22706Orientation.signs 11 0x21303210215321303210215321303210a27595a42153) = box22706_14_gram1_run0 :=
  box22706_14_gram1_run0_eq

def box22706_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram1_run0 0 0 4 5 (72262136199548) false).map Grid.toRows)
def box22706_14_gram1_left : Option (Grid 12) := box22706_14_gram1_leftRows.map Grid.ofRows
theorem box22706_14_gram1_left_eq : splitChild? row22706Orientation.signs box22706_14_gram1_run0 0 0 4 5 (72262136199548) false = box22706_14_gram1_left := by decide +kernel

def box22706_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram1_run0 0 0 4 5 (72262136199548) true).map Grid.toRows)
def box22706_14_gram1_right : Option (Grid 12) := box22706_14_gram1_rightRows.map Grid.ofRows
theorem box22706_14_gram1_right_eq : splitChild? row22706Orientation.signs box22706_14_gram1_run0 0 0 4 5 (72262136199548) true = box22706_14_gram1_right := by decide +kernel

def box22706_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram1_right.bind (run row22706Orientation.signs 3 0xa341a1544351))).map Grid.toRows)
def box22706_14_gram3_run0 : Option (Grid 12) := box22706_14_gram3_run0Rows.map Grid.ofRows
theorem box22706_14_gram3_run0_eq : (box22706_14_gram1_right.bind (run row22706Orientation.signs 3 0xa341a1544351)) = box22706_14_gram3_run0 := by decide +kernel

theorem box22706_14_gram3_run : box22706_14_gram1_right.bind (run row22706Orientation.signs 3 0xa341a1544351) = box22706_14_gram3_run0 :=
  box22706_14_gram3_run0_eq

def box22706_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram3_run0 0 0 0 5 (179132462528967) false).map Grid.toRows)
def box22706_14_gram3_left : Option (Grid 12) := box22706_14_gram3_leftRows.map Grid.ofRows
theorem box22706_14_gram3_left_eq : splitChild? row22706Orientation.signs box22706_14_gram3_run0 0 0 0 5 (179132462528967) false = box22706_14_gram3_left := by decide +kernel

def box22706_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram3_run0 0 0 0 5 (179132462528967) true).map Grid.toRows)
def box22706_14_gram3_right : Option (Grid 12) := box22706_14_gram3_rightRows.map Grid.ofRows
theorem box22706_14_gram3_right_eq : splitChild? row22706Orientation.signs box22706_14_gram3_run0 0 0 0 5 (179132462528967) true = box22706_14_gram3_right := by decide +kernel

theorem box22706_14_gram7_run : box22706_14_gram3_right.bind (run row22706Orientation.signs 0 0x0) = box22706_14_gram3_right :=
  run_from_zero row22706Orientation.signs 0 box22706_14_gram3_right

def box22706_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram3_right 0 0 4 5 (92034444883985) false).map Grid.toRows)
def box22706_14_gram7_left : Option (Grid 12) := box22706_14_gram7_leftRows.map Grid.ofRows
theorem box22706_14_gram7_left_eq : splitChild? row22706Orientation.signs box22706_14_gram3_right 0 0 4 5 (92034444883985) false = box22706_14_gram7_left := by decide +kernel

def box22706_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram3_right 0 0 4 5 (92034444883985) true).map Grid.toRows)
def box22706_14_gram7_right : Option (Grid 12) := box22706_14_gram7_rightRows.map Grid.ofRows
theorem box22706_14_gram7_right_eq : splitChild? row22706Orientation.signs box22706_14_gram3_right 0 0 4 5 (92034444883985) true = box22706_14_gram7_right := by decide +kernel

def box22706_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram7_left.bind (run row22706Orientation.signs 1 0xa154))).map Grid.toRows)
def box22706_14_gram8_run0 : Option (Grid 12) := box22706_14_gram8_run0Rows.map Grid.ofRows
theorem box22706_14_gram8_run0_eq : (box22706_14_gram7_left.bind (run row22706Orientation.signs 1 0xa154)) = box22706_14_gram8_run0 := by decide +kernel

theorem box22706_14_gram8_run : box22706_14_gram7_left.bind (run row22706Orientation.signs 1 0xa154) = box22706_14_gram8_run0 :=
  box22706_14_gram8_run0_eq

def box22706_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram8_run0 0 0 0 5 (194230942135736) false).map Grid.toRows)
def box22706_14_gram8_left : Option (Grid 12) := box22706_14_gram8_leftRows.map Grid.ofRows
theorem box22706_14_gram8_left_eq : splitChild? row22706Orientation.signs box22706_14_gram8_run0 0 0 0 5 (194230942135736) false = box22706_14_gram8_left := by decide +kernel

def box22706_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram8_run0 0 0 0 5 (194230942135736) true).map Grid.toRows)
def box22706_14_gram8_right : Option (Grid 12) := box22706_14_gram8_rightRows.map Grid.ofRows
theorem box22706_14_gram8_right_eq : splitChild? row22706Orientation.signs box22706_14_gram8_run0 0 0 0 5 (194230942135736) true = box22706_14_gram8_right := by decide +kernel

def box22706_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram8_right.bind (run row22706Orientation.signs 4 0xa732a253a3515310))).map Grid.toRows)
def box22706_14_gram16_run0 : Option (Grid 12) := box22706_14_gram16_run0Rows.map Grid.ofRows
theorem box22706_14_gram16_run0_eq : (box22706_14_gram8_right.bind (run row22706Orientation.signs 4 0xa732a253a3515310)) = box22706_14_gram16_run0 := by decide +kernel

theorem box22706_14_gram16_run : box22706_14_gram8_right.bind (run row22706Orientation.signs 4 0xa732a253a3515310) = box22706_14_gram16_run0 :=
  box22706_14_gram16_run0_eq

def box22706_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram16_run0 0 0 4 5 (82148290541766) false).map Grid.toRows)
def box22706_14_gram16_left : Option (Grid 12) := box22706_14_gram16_leftRows.map Grid.ofRows
theorem box22706_14_gram16_left_eq : splitChild? row22706Orientation.signs box22706_14_gram16_run0 0 0 4 5 (82148290541766) false = box22706_14_gram16_left := by decide +kernel

def box22706_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram16_run0 0 0 4 5 (82148290541766) true).map Grid.toRows)
def box22706_14_gram16_right : Option (Grid 12) := box22706_14_gram16_rightRows.map Grid.ofRows
theorem box22706_14_gram16_right_eq : splitChild? row22706Orientation.signs box22706_14_gram16_run0 0 0 4 5 (82148290541766) true = box22706_14_gram16_right := by decide +kernel

def box22706_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram16_left.bind (run row22706Orientation.signs 32 0xb29692a390a3b9a2605264906540b296b9a260526490a9406540b29692a390a3b9a26052b296b9a26490a9406540b2a692a390a3a25332a0a940a64090a3a253a051a3416490a15443514051))).map Grid.toRows)
def box22706_14_gram17_run0 : Option (Grid 12) := box22706_14_gram17_run0Rows.map Grid.ofRows
theorem box22706_14_gram17_run0_eq : (box22706_14_gram16_left.bind (run row22706Orientation.signs 32 0xb29692a390a3b9a2605264906540b296b9a260526490a9406540b29692a390a3b9a26052b296b9a26490a9406540b2a692a390a3a25332a0a940a64090a3a253a051a3416490a15443514051)) = box22706_14_gram17_run0 := by decide +kernel

def box22706_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram17_run0.bind (run row22706Orientation.signs 6 0xb29692a390a3b9a260526490))).map Grid.toRows)
def box22706_14_gram17_run32 : Option (Grid 12) := box22706_14_gram17_run32Rows.map Grid.ofRows
theorem box22706_14_gram17_run32_eq : (box22706_14_gram17_run0.bind (run row22706Orientation.signs 6 0xb29692a390a3b9a260526490)) = box22706_14_gram17_run32 := by decide +kernel

theorem box22706_14_gram17_run : box22706_14_gram16_left.bind (run row22706Orientation.signs 38 0xb29692a390a3b9a2605264906540b296b9a260526490a9406540b29692a390a3b9a26052b296b9a26490a9406540b2a692a390a3a25332a0a940a64090a3a253a051a3416490a15443514051) = box22706_14_gram17_run32 :=
  run_from_eq row22706Orientation.signs 32 6 0xb29692a390a3b9a2605264906540b296b9a260526490a9406540b29692a390a3b9a26052b296b9a26490a9406540b2a692a390a3a25332a0a940a64090a3a253a051a3416490a15443514051 box22706_14_gram17_run0_eq (box22706_14_gram17_run32_eq)

def box22706_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram17_run32 0 0 0 5 (201780181939121) false).map Grid.toRows)
def box22706_14_gram17_left : Option (Grid 12) := box22706_14_gram17_leftRows.map Grid.ofRows
theorem box22706_14_gram17_left_eq : splitChild? row22706Orientation.signs box22706_14_gram17_run32 0 0 0 5 (201780181939121) false = box22706_14_gram17_left := by decide +kernel

def box22706_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram17_run32 0 0 0 5 (201780181939121) true).map Grid.toRows)
def box22706_14_gram17_right : Option (Grid 12) := box22706_14_gram17_rightRows.map Grid.ofRows
theorem box22706_14_gram17_right_eq : splitChild? row22706Orientation.signs box22706_14_gram17_run32 0 0 0 5 (201780181939121) true = box22706_14_gram17_right := by decide +kernel

def box22706_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram16_right.bind (run row22706Orientation.signs 3 0x6490a1544051))).map Grid.toRows)
def box22706_14_gram24_run0 : Option (Grid 12) := box22706_14_gram24_run0Rows.map Grid.ofRows
theorem box22706_14_gram24_run0_eq : (box22706_14_gram16_right.bind (run row22706Orientation.signs 3 0x6490a1544051)) = box22706_14_gram24_run0 := by decide +kernel

theorem box22706_14_gram24_run : box22706_14_gram16_right.bind (run row22706Orientation.signs 3 0x6490a1544051) = box22706_14_gram24_run0 :=
  box22706_14_gram24_run0_eq

def box22706_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram24_run0 0 0 0 5 (201780181939121) false).map Grid.toRows)
def box22706_14_gram24_left : Option (Grid 12) := box22706_14_gram24_leftRows.map Grid.ofRows
theorem box22706_14_gram24_left_eq : splitChild? row22706Orientation.signs box22706_14_gram24_run0 0 0 0 5 (201780181939121) false = box22706_14_gram24_left := by decide +kernel

def box22706_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram24_run0 0 0 0 5 (201780181939121) true).map Grid.toRows)
def box22706_14_gram24_right : Option (Grid 12) := box22706_14_gram24_rightRows.map Grid.ofRows
theorem box22706_14_gram24_right_eq : splitChild? row22706Orientation.signs box22706_14_gram24_run0 0 0 0 5 (201780181939121) true = box22706_14_gram24_right := by decide +kernel

theorem box22706_14_gram39_run : box22706_14_gram7_right.bind (run row22706Orientation.signs 0 0x0) = box22706_14_gram7_right :=
  run_from_zero row22706Orientation.signs 0 box22706_14_gram7_right

def box22706_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram7_right 0 0 0 5 (194230942135736) false).map Grid.toRows)
def box22706_14_gram39_left : Option (Grid 12) := box22706_14_gram39_leftRows.map Grid.ofRows
theorem box22706_14_gram39_left_eq : splitChild? row22706Orientation.signs box22706_14_gram7_right 0 0 0 5 (194230942135736) false = box22706_14_gram39_left := by decide +kernel

def box22706_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram7_right 0 0 0 5 (194230942135736) true).map Grid.toRows)
def box22706_14_gram39_right : Option (Grid 12) := box22706_14_gram39_rightRows.map Grid.ofRows
theorem box22706_14_gram39_right_eq : splitChild? row22706Orientation.signs box22706_14_gram7_right 0 0 0 5 (194230942135736) true = box22706_14_gram39_right := by decide +kernel

def box22706_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram39_left.bind (run row22706Orientation.signs 4 0xa753753280515310))).map Grid.toRows)
def box22706_14_gram40_run0 : Option (Grid 12) := box22706_14_gram40_run0Rows.map Grid.ofRows
theorem box22706_14_gram40_run0_eq : (box22706_14_gram39_left.bind (run row22706Orientation.signs 4 0xa753753280515310)) = box22706_14_gram40_run0 := by decide +kernel

theorem box22706_14_gram40_run : box22706_14_gram39_left.bind (run row22706Orientation.signs 4 0xa753753280515310) = box22706_14_gram40_run0 :=
  box22706_14_gram40_run0_eq

def box22706_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram40_run0 0 0 4 5 (101920599226204) false).map Grid.toRows)
def box22706_14_gram40_left : Option (Grid 12) := box22706_14_gram40_leftRows.map Grid.ofRows
theorem box22706_14_gram40_left_eq : splitChild? row22706Orientation.signs box22706_14_gram40_run0 0 0 4 5 (101920599226204) false = box22706_14_gram40_left := by decide +kernel

def box22706_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram40_run0 0 0 4 5 (101920599226204) true).map Grid.toRows)
def box22706_14_gram40_right : Option (Grid 12) := box22706_14_gram40_rightRows.map Grid.ofRows
theorem box22706_14_gram40_right_eq : splitChild? row22706Orientation.signs box22706_14_gram40_run0 0 0 4 5 (101920599226204) true = box22706_14_gram40_right := by decide +kernel

def box22706_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram39_right.bind (run row22706Orientation.signs 11 0x7532321021533210a75321537532a351325021505310))).map Grid.toRows)
def box22706_14_gram53_run0 : Option (Grid 12) := box22706_14_gram53_run0Rows.map Grid.ofRows
theorem box22706_14_gram53_run0_eq : (box22706_14_gram39_right.bind (run row22706Orientation.signs 11 0x7532321021533210a75321537532a351325021505310)) = box22706_14_gram53_run0 := by decide +kernel

theorem box22706_14_gram53_run : box22706_14_gram39_right.bind (run row22706Orientation.signs 11 0x7532321021533210a75321537532a351325021505310) = box22706_14_gram53_run0 :=
  box22706_14_gram53_run0_eq

def box22706_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram53_run0 0 0 4 5 (101920599226204) false).map Grid.toRows)
def box22706_14_gram53_left : Option (Grid 12) := box22706_14_gram53_leftRows.map Grid.ofRows
theorem box22706_14_gram53_left_eq : splitChild? row22706Orientation.signs box22706_14_gram53_run0 0 0 4 5 (101920599226204) false = box22706_14_gram53_left := by decide +kernel

def box22706_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram53_run0 0 0 4 5 (101920599226204) true).map Grid.toRows)
def box22706_14_gram53_right : Option (Grid 12) := box22706_14_gram53_rightRows.map Grid.ofRows
theorem box22706_14_gram53_right_eq : splitChild? row22706Orientation.signs box22706_14_gram53_run0 0 0 4 5 (101920599226204) true = box22706_14_gram53_right := by decide +kernel

def box22706_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram53_right.bind (run row22706Orientation.signs 6 0x807370a4a051a754a1544051))).map Grid.toRows)
def box22706_14_gram69_run0 : Option (Grid 12) := box22706_14_gram69_run0Rows.map Grid.ofRows
theorem box22706_14_gram69_run0_eq : (box22706_14_gram53_right.bind (run row22706Orientation.signs 6 0x807370a4a051a754a1544051)) = box22706_14_gram69_run0 := by decide +kernel

theorem box22706_14_gram69_run : box22706_14_gram53_right.bind (run row22706Orientation.signs 6 0x807370a4a051a754a1544051) = box22706_14_gram69_run0 :=
  box22706_14_gram69_run0_eq

def box22706_14_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram69_run0 0 0 0 5 (201780181939121) false).map Grid.toRows)
def box22706_14_gram69_left : Option (Grid 12) := box22706_14_gram69_leftRows.map Grid.ofRows
theorem box22706_14_gram69_left_eq : splitChild? row22706Orientation.signs box22706_14_gram69_run0 0 0 0 5 (201780181939121) false = box22706_14_gram69_left := by decide +kernel

def box22706_14_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram69_run0 0 0 0 5 (201780181939121) true).map Grid.toRows)
def box22706_14_gram69_right : Option (Grid 12) := box22706_14_gram69_rightRows.map Grid.ofRows
theorem box22706_14_gram69_right_eq : splitChild? row22706Orientation.signs box22706_14_gram69_run0 0 0 0 5 (201780181939121) true = box22706_14_gram69_right := by decide +kernel

def box22706_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram0_right.bind (run row22706Orientation.signs 4 0x2130321021533210))).map Grid.toRows)
def box22706_14_gram84_run0 : Option (Grid 12) := box22706_14_gram84_run0Rows.map Grid.ofRows
theorem box22706_14_gram84_run0_eq : (box22706_14_gram0_right.bind (run row22706Orientation.signs 4 0x2130321021533210)) = box22706_14_gram84_run0 := by decide +kernel

theorem box22706_14_gram84_run : box22706_14_gram0_right.bind (run row22706Orientation.signs 4 0x2130321021533210) = box22706_14_gram84_run0 :=
  box22706_14_gram84_run0_eq

def box22706_14_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram84_run0 0 0 4 5 (147434549342989) false).map Grid.toRows)
def box22706_14_gram84_left : Option (Grid 12) := box22706_14_gram84_leftRows.map Grid.ofRows
theorem box22706_14_gram84_left_eq : splitChild? row22706Orientation.signs box22706_14_gram84_run0 0 0 4 5 (147434549342989) false = box22706_14_gram84_left := by decide +kernel

def box22706_14_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram84_run0 0 0 4 5 (147434549342989) true).map Grid.toRows)
def box22706_14_gram84_right : Option (Grid 12) := box22706_14_gram84_rightRows.map Grid.ofRows
theorem box22706_14_gram84_right_eq : splitChild? row22706Orientation.signs box22706_14_gram84_run0 0 0 4 5 (147434549342989) true = box22706_14_gram84_right := by decide +kernel

def box22706_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram84_left.bind (run row22706Orientation.signs 6 0xa3416490a154435140519541))).map Grid.toRows)
def box22706_14_gram85_run0 : Option (Grid 12) := box22706_14_gram85_run0Rows.map Grid.ofRows
theorem box22706_14_gram85_run0_eq : (box22706_14_gram84_left.bind (run row22706Orientation.signs 6 0xa3416490a154435140519541)) = box22706_14_gram85_run0 := by decide +kernel

theorem box22706_14_gram85_run : box22706_14_gram84_left.bind (run row22706Orientation.signs 6 0xa3416490a154435140519541) = box22706_14_gram85_run0 :=
  box22706_14_gram85_run0_eq

def box22706_14_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram85_run0 0 0 0 5 (179132462528967) false).map Grid.toRows)
def box22706_14_gram85_left : Option (Grid 12) := box22706_14_gram85_leftRows.map Grid.ofRows
theorem box22706_14_gram85_left_eq : splitChild? row22706Orientation.signs box22706_14_gram85_run0 0 0 0 5 (179132462528967) false = box22706_14_gram85_left := by decide +kernel

def box22706_14_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram85_run0 0 0 0 5 (179132462528967) true).map Grid.toRows)
def box22706_14_gram85_right : Option (Grid 12) := box22706_14_gram85_rightRows.map Grid.ofRows
theorem box22706_14_gram85_right_eq : splitChild? row22706Orientation.signs box22706_14_gram85_run0 0 0 0 5 (179132462528967) true = box22706_14_gram85_right := by decide +kernel

def box22706_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram85_right.bind (run row22706Orientation.signs 1 0xa051))).map Grid.toRows)
def box22706_14_gram89_run0 : Option (Grid 12) := box22706_14_gram89_run0Rows.map Grid.ofRows
theorem box22706_14_gram89_run0_eq : (box22706_14_gram85_right.bind (run row22706Orientation.signs 1 0xa051)) = box22706_14_gram89_run0 := by decide +kernel

theorem box22706_14_gram89_run : box22706_14_gram85_right.bind (run row22706Orientation.signs 1 0xa051) = box22706_14_gram89_run0 :=
  box22706_14_gram89_run0_eq

def box22706_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram89_run0 0 0 4 5 (129620651455706) false).map Grid.toRows)
def box22706_14_gram89_left : Option (Grid 12) := box22706_14_gram89_leftRows.map Grid.ofRows
theorem box22706_14_gram89_left_eq : splitChild? row22706Orientation.signs box22706_14_gram89_run0 0 0 4 5 (129620651455706) false = box22706_14_gram89_left := by decide +kernel

def box22706_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram89_run0 0 0 4 5 (129620651455706) true).map Grid.toRows)
def box22706_14_gram89_right : Option (Grid 12) := box22706_14_gram89_rightRows.map Grid.ofRows
theorem box22706_14_gram89_right_eq : splitChild? row22706Orientation.signs box22706_14_gram89_run0 0 0 4 5 (129620651455706) true = box22706_14_gram89_right := by decide +kernel

def box22706_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram89_left.bind (run row22706Orientation.signs 3 0xa354a1544351))).map Grid.toRows)
def box22706_14_gram90_run0 : Option (Grid 12) := box22706_14_gram90_run0Rows.map Grid.ofRows
theorem box22706_14_gram90_run0_eq : (box22706_14_gram89_left.bind (run row22706Orientation.signs 3 0xa354a1544351)) = box22706_14_gram90_run0 := by decide +kernel

theorem box22706_14_gram90_run : box22706_14_gram89_left.bind (run row22706Orientation.signs 3 0xa354a1544351) = box22706_14_gram90_run0 :=
  box22706_14_gram90_run0_eq

def box22706_14_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram90_run0 0 0 0 5 (194230942135736) false).map Grid.toRows)
def box22706_14_gram90_left : Option (Grid 12) := box22706_14_gram90_leftRows.map Grid.ofRows
theorem box22706_14_gram90_left_eq : splitChild? row22706Orientation.signs box22706_14_gram90_run0 0 0 0 5 (194230942135736) false = box22706_14_gram90_left := by decide +kernel

def box22706_14_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram90_run0 0 0 0 5 (194230942135736) true).map Grid.toRows)
def box22706_14_gram90_right : Option (Grid 12) := box22706_14_gram90_rightRows.map Grid.ofRows
theorem box22706_14_gram90_right_eq : splitChild? row22706Orientation.signs box22706_14_gram90_run0 0 0 0 5 (194230942135736) true = box22706_14_gram90_right := by decide +kernel

def box22706_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram90_left.bind (run row22706Orientation.signs 10 0x64903210a7436052a35180514051215065405310))).map Grid.toRows)
def box22706_14_gram91_run0 : Option (Grid 12) := box22706_14_gram91_run0Rows.map Grid.ofRows
theorem box22706_14_gram91_run0_eq : (box22706_14_gram90_left.bind (run row22706Orientation.signs 10 0x64903210a7436052a35180514051215065405310)) = box22706_14_gram91_run0 := by decide +kernel

theorem box22706_14_gram91_run : box22706_14_gram90_left.bind (run row22706Orientation.signs 10 0x64903210a7436052a35180514051215065405310) = box22706_14_gram91_run0 :=
  box22706_14_gram91_run0_eq

def box22706_14_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram91_run0 0 0 4 5 (120713702512064) false).map Grid.toRows)
def box22706_14_gram91_left : Option (Grid 12) := box22706_14_gram91_leftRows.map Grid.ofRows
theorem box22706_14_gram91_left_eq : splitChild? row22706Orientation.signs box22706_14_gram91_run0 0 0 4 5 (120713702512064) false = box22706_14_gram91_left := by decide +kernel

def box22706_14_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram91_run0 0 0 4 5 (120713702512064) true).map Grid.toRows)
def box22706_14_gram91_right : Option (Grid 12) := box22706_14_gram91_rightRows.map Grid.ofRows
theorem box22706_14_gram91_right_eq : splitChild? row22706Orientation.signs box22706_14_gram91_run0 0 0 4 5 (120713702512064) true = box22706_14_gram91_right := by decide +kernel

def box22706_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram90_right.bind (run row22706Orientation.signs 3 0x7532a3515310))).map Grid.toRows)
def box22706_14_gram102_run0 : Option (Grid 12) := box22706_14_gram102_run0Rows.map Grid.ofRows
theorem box22706_14_gram102_run0_eq : (box22706_14_gram90_right.bind (run row22706Orientation.signs 3 0x7532a3515310)) = box22706_14_gram102_run0 := by decide +kernel

theorem box22706_14_gram102_run : box22706_14_gram90_right.bind (run row22706Orientation.signs 3 0x7532a3515310) = box22706_14_gram102_run0 :=
  box22706_14_gram102_run0_eq

def box22706_14_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram102_run0 0 0 4 5 (120713702512064) false).map Grid.toRows)
def box22706_14_gram102_left : Option (Grid 12) := box22706_14_gram102_leftRows.map Grid.ofRows
theorem box22706_14_gram102_left_eq : splitChild? row22706Orientation.signs box22706_14_gram102_run0 0 0 4 5 (120713702512064) false = box22706_14_gram102_left := by decide +kernel

def box22706_14_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram102_run0 0 0 4 5 (120713702512064) true).map Grid.toRows)
def box22706_14_gram102_right : Option (Grid 12) := box22706_14_gram102_rightRows.map Grid.ofRows
theorem box22706_14_gram102_right_eq : splitChild? row22706Orientation.signs box22706_14_gram102_run0 0 0 4 5 (120713702512064) true = box22706_14_gram102_right := by decide +kernel

def box22706_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram102_right.bind (run row22706Orientation.signs 3 0xa743a351a154))).map Grid.toRows)
def box22706_14_gram114_run0 : Option (Grid 12) := box22706_14_gram114_run0Rows.map Grid.ofRows
theorem box22706_14_gram114_run0_eq : (box22706_14_gram102_right.bind (run row22706Orientation.signs 3 0xa743a351a154)) = box22706_14_gram114_run0 := by decide +kernel

theorem box22706_14_gram114_run : box22706_14_gram102_right.bind (run row22706Orientation.signs 3 0xa743a351a154) = box22706_14_gram114_run0 :=
  box22706_14_gram114_run0_eq

def box22706_14_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram114_run0 0 0 0 5 (201780181939121) false).map Grid.toRows)
def box22706_14_gram114_left : Option (Grid 12) := box22706_14_gram114_leftRows.map Grid.ofRows
theorem box22706_14_gram114_left_eq : splitChild? row22706Orientation.signs box22706_14_gram114_run0 0 0 0 5 (201780181939121) false = box22706_14_gram114_left := by decide +kernel

def box22706_14_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram114_run0 0 0 0 5 (201780181939121) true).map Grid.toRows)
def box22706_14_gram114_right : Option (Grid 12) := box22706_14_gram114_rightRows.map Grid.ofRows
theorem box22706_14_gram114_right_eq : splitChild? row22706Orientation.signs box22706_14_gram114_run0 0 0 0 5 (201780181939121) true = box22706_14_gram114_right := by decide +kernel

def box22706_14_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram89_right.bind (run row22706Orientation.signs 1 0xa240))).map Grid.toRows)
def box22706_14_gram127_run0 : Option (Grid 12) := box22706_14_gram127_run0Rows.map Grid.ofRows
theorem box22706_14_gram127_run0_eq : (box22706_14_gram89_right.bind (run row22706Orientation.signs 1 0xa240)) = box22706_14_gram127_run0 := by decide +kernel

theorem box22706_14_gram127_run : box22706_14_gram89_right.bind (run row22706Orientation.signs 1 0xa240) = box22706_14_gram127_run0 :=
  box22706_14_gram127_run0_eq

def box22706_14_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram127_run0 0 0 0 5 (194230942135736) false).map Grid.toRows)
def box22706_14_gram127_left : Option (Grid 12) := box22706_14_gram127_leftRows.map Grid.ofRows
theorem box22706_14_gram127_left_eq : splitChild? row22706Orientation.signs box22706_14_gram127_run0 0 0 0 5 (194230942135736) false = box22706_14_gram127_left := by decide +kernel

def box22706_14_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram127_run0 0 0 0 5 (194230942135736) true).map Grid.toRows)
def box22706_14_gram127_right : Option (Grid 12) := box22706_14_gram127_rightRows.map Grid.ofRows
theorem box22706_14_gram127_right_eq : splitChild? row22706Orientation.signs box22706_14_gram127_run0 0 0 0 5 (194230942135736) true = box22706_14_gram127_right := by decide +kernel

def box22706_14_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram127_right.bind (run row22706Orientation.signs 1 0x5310))).map Grid.toRows)
def box22706_14_gram135_run0 : Option (Grid 12) := box22706_14_gram135_run0Rows.map Grid.ofRows
theorem box22706_14_gram135_run0_eq : (box22706_14_gram127_right.bind (run row22706Orientation.signs 1 0x5310)) = box22706_14_gram135_run0 := by decide +kernel

theorem box22706_14_gram135_run : box22706_14_gram127_right.bind (run row22706Orientation.signs 1 0x5310) = box22706_14_gram135_run0 :=
  box22706_14_gram135_run0_eq

def box22706_14_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram135_run0 0 0 4 5 (138527600399347) false).map Grid.toRows)
def box22706_14_gram135_left : Option (Grid 12) := box22706_14_gram135_leftRows.map Grid.ofRows
theorem box22706_14_gram135_left_eq : splitChild? row22706Orientation.signs box22706_14_gram135_run0 0 0 4 5 (138527600399347) false = box22706_14_gram135_left := by decide +kernel

def box22706_14_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram135_run0 0 0 4 5 (138527600399347) true).map Grid.toRows)
def box22706_14_gram135_right : Option (Grid 12) := box22706_14_gram135_rightRows.map Grid.ofRows
theorem box22706_14_gram135_right_eq : splitChild? row22706Orientation.signs box22706_14_gram135_run0 0 0 4 5 (138527600399347) true = box22706_14_gram135_right := by decide +kernel

def box22706_14_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram135_left.bind (run row22706Orientation.signs 5 0x9541a354a15491434351))).map Grid.toRows)
def box22706_14_gram136_run0 : Option (Grid 12) := box22706_14_gram136_run0Rows.map Grid.ofRows
theorem box22706_14_gram136_run0_eq : (box22706_14_gram135_left.bind (run row22706Orientation.signs 5 0x9541a354a15491434351)) = box22706_14_gram136_run0 := by decide +kernel

theorem box22706_14_gram136_run : box22706_14_gram135_left.bind (run row22706Orientation.signs 5 0x9541a354a15491434351) = box22706_14_gram136_run0 :=
  box22706_14_gram136_run0_eq

def box22706_14_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram136_run0 0 0 0 5 (201780181939121) false).map Grid.toRows)
def box22706_14_gram136_left : Option (Grid 12) := box22706_14_gram136_leftRows.map Grid.ofRows
theorem box22706_14_gram136_left_eq : splitChild? row22706Orientation.signs box22706_14_gram136_run0 0 0 0 5 (201780181939121) false = box22706_14_gram136_left := by decide +kernel

def box22706_14_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram136_run0 0 0 0 5 (201780181939121) true).map Grid.toRows)
def box22706_14_gram136_right : Option (Grid 12) := box22706_14_gram136_rightRows.map Grid.ofRows
theorem box22706_14_gram136_right_eq : splitChild? row22706Orientation.signs box22706_14_gram136_run0 0 0 0 5 (201780181939121) true = box22706_14_gram136_right := by decide +kernel

def box22706_14_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram84_right.bind (run row22706Orientation.signs 32 0x548797857194957497548093985342539143753285715371435140519541503143903240843054879785719495749754809398534253914375328571537143514051954143903240843054879785719495749754809398534253753285715371405195414390324084305487978571949574975442539143753243514051954143903240843054879785753240519541439032408430548780939853405195414390843054879875847595744253914375324351405195415487a3419140843043754390))).map Grid.toRows)
def box22706_14_gram156_run0 : Option (Grid 12) := box22706_14_gram156_run0Rows.map Grid.ofRows
theorem box22706_14_gram156_run0_eq : (box22706_14_gram84_right.bind (run row22706Orientation.signs 32 0x548797857194957497548093985342539143753285715371435140519541503143903240843054879785719495749754809398534253914375328571537143514051954143903240843054879785719495749754809398534253753285715371405195414390324084305487978571949574975442539143753243514051954143903240843054879785753240519541439032408430548780939853405195414390843054879875847595744253914375324351405195415487a3419140843043754390)) = box22706_14_gram156_run0 := by decide +kernel

def box22706_14_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram156_run0.bind (run row22706Orientation.signs 32 0x548797857194957497548093985342539143753285715371435140519541503143903240843054879785719495749754809398534253914375328571537143514051954143903240843054879785719495749754809398534253753285715371405195414390324084305487978571949574975442539143753243514051954143903240))).map Grid.toRows)
def box22706_14_gram156_run32 : Option (Grid 12) := box22706_14_gram156_run32Rows.map Grid.ofRows
theorem box22706_14_gram156_run32_eq : (box22706_14_gram156_run0.bind (run row22706Orientation.signs 32 0x548797857194957497548093985342539143753285715371435140519541503143903240843054879785719495749754809398534253914375328571537143514051954143903240843054879785719495749754809398534253753285715371405195414390324084305487978571949574975442539143753243514051954143903240)) = box22706_14_gram156_run32 := by decide +kernel

def box22706_14_gram156_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram156_run32.bind (run row22706Orientation.signs 32 0x5487978571949574975480939853425391437532857153714351405195415031439032408430548797857194957497548093985342539143753285715371435140519541))).map Grid.toRows)
def box22706_14_gram156_run64 : Option (Grid 12) := box22706_14_gram156_run64Rows.map Grid.ofRows
theorem box22706_14_gram156_run64_eq : (box22706_14_gram156_run32.bind (run row22706Orientation.signs 32 0x5487978571949574975480939853425391437532857153714351405195415031439032408430548797857194957497548093985342539143753285715371435140519541)) = box22706_14_gram156_run64 := by decide +kernel

def box22706_14_gram156_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram156_run64.bind (run row22706Orientation.signs 2 0x54879785))).map Grid.toRows)
def box22706_14_gram156_run96 : Option (Grid 12) := box22706_14_gram156_run96Rows.map Grid.ofRows
theorem box22706_14_gram156_run96_eq : (box22706_14_gram156_run64.bind (run row22706Orientation.signs 2 0x54879785)) = box22706_14_gram156_run96 := by decide +kernel

theorem box22706_14_gram156_run : box22706_14_gram84_right.bind (run row22706Orientation.signs 98 0x548797857194957497548093985342539143753285715371435140519541503143903240843054879785719495749754809398534253914375328571537143514051954143903240843054879785719495749754809398534253753285715371405195414390324084305487978571949574975442539143753243514051954143903240843054879785753240519541439032408430548780939853405195414390843054879875847595744253914375324351405195415487a3419140843043754390) = box22706_14_gram156_run96 :=
  run_from_eq row22706Orientation.signs 32 66 0x548797857194957497548093985342539143753285715371435140519541503143903240843054879785719495749754809398534253914375328571537143514051954143903240843054879785719495749754809398534253753285715371405195414390324084305487978571949574975442539143753243514051954143903240843054879785753240519541439032408430548780939853405195414390843054879875847595744253914375324351405195415487a3419140843043754390 box22706_14_gram156_run0_eq (run_from_eq row22706Orientation.signs 32 34 0x548797857194957497548093985342539143753285715371435140519541503143903240843054879785719495749754809398534253914375328571537143514051954143903240843054879785719495749754809398534253753285715371405195414390324084305487978571949574975442539143753243514051954143903240 box22706_14_gram156_run32_eq (run_from_eq row22706Orientation.signs 32 2 0x5487978571949574975480939853425391437532857153714351405195415031439032408430548797857194957497548093985342539143753285715371435140519541 box22706_14_gram156_run64_eq (box22706_14_gram156_run96_eq)))

def box22706_14_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram156_run96 0 0 0 5 (183156277445472) false).map Grid.toRows)
def box22706_14_gram156_left : Option (Grid 12) := box22706_14_gram156_leftRows.map Grid.ofRows
theorem box22706_14_gram156_left_eq : splitChild? row22706Orientation.signs box22706_14_gram156_run96 0 0 0 5 (183156277445472) false = box22706_14_gram156_left := by decide +kernel

def box22706_14_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram156_run96 0 0 0 5 (183156277445472) true).map Grid.toRows)
def box22706_14_gram156_right : Option (Grid 12) := box22706_14_gram156_rightRows.map Grid.ofRows
theorem box22706_14_gram156_right_eq : splitChild? row22706Orientation.signs box22706_14_gram156_run96 0 0 0 5 (183156277445472) true = box22706_14_gram156_right := by decide +kernel

theorem box22706_14_gram160_run : box22706_14_gram156_right.bind (run row22706Orientation.signs 0 0x0) = box22706_14_gram156_right :=
  run_from_zero row22706Orientation.signs 0 box22706_14_gram156_right

def box22706_14_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram156_right 0 0 4 5 (163439209585111) false).map Grid.toRows)
def box22706_14_gram160_left : Option (Grid 12) := box22706_14_gram160_leftRows.map Grid.ofRows
theorem box22706_14_gram160_left_eq : splitChild? row22706Orientation.signs box22706_14_gram156_right 0 0 4 5 (163439209585111) false = box22706_14_gram160_left := by decide +kernel

def box22706_14_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram156_right 0 0 4 5 (163439209585111) true).map Grid.toRows)
def box22706_14_gram160_right : Option (Grid 12) := box22706_14_gram160_rightRows.map Grid.ofRows
theorem box22706_14_gram160_right_eq : splitChild? row22706Orientation.signs box22706_14_gram156_right 0 0 4 5 (163439209585111) true = box22706_14_gram160_right := by decide +kernel

def box22706_14_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram160_left.bind (run row22706Orientation.signs 7 0x809371a49874a7549754a1549541))).map Grid.toRows)
def box22706_14_gram161_run0 : Option (Grid 12) := box22706_14_gram161_run0Rows.map Grid.ofRows
theorem box22706_14_gram161_run0_eq : (box22706_14_gram160_left.bind (run row22706Orientation.signs 7 0x809371a49874a7549754a1549541)) = box22706_14_gram161_run0 := by decide +kernel

theorem box22706_14_gram161_run : box22706_14_gram160_left.bind (run row22706Orientation.signs 7 0x809371a49874a7549754a1549541) = box22706_14_gram161_run0 :=
  box22706_14_gram161_run0_eq

def box22706_14_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram161_run0 0 0 0 5 (196242849593989) false).map Grid.toRows)
def box22706_14_gram161_left : Option (Grid 12) := box22706_14_gram161_leftRows.map Grid.ofRows
theorem box22706_14_gram161_left_eq : splitChild? row22706Orientation.signs box22706_14_gram161_run0 0 0 0 5 (196242849593989) false = box22706_14_gram161_left := by decide +kernel

def box22706_14_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram161_run0 0 0 0 5 (196242849593989) true).map Grid.toRows)
def box22706_14_gram161_right : Option (Grid 12) := box22706_14_gram161_rightRows.map Grid.ofRows
theorem box22706_14_gram161_right_eq : splitChild? row22706Orientation.signs box22706_14_gram161_run0 0 0 0 5 (196242849593989) true = box22706_14_gram161_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
