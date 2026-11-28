module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22706 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22706_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22706Pattern row22706Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box22706_15_start : Option (Grid 12) := box22706_15_startRows.map Grid.ofRows
theorem box22706_15_start_eq : (some (angleStart row22706Pattern row22706Cuts (209329421742506, 209698857649439))) = box22706_15_start := by decide +kernel

def box22706_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_start.bind (run row22706Orientation.signs 11 0x50315021213032102153857154715371735185312130))).map Grid.toRows)
def box22706_15_gram0_run0 : Option (Grid 12) := box22706_15_gram0_run0Rows.map Grid.ofRows
theorem box22706_15_gram0_run0_eq : (box22706_15_start.bind (run row22706Orientation.signs 11 0x50315021213032102153857154715371735185312130)) = box22706_15_gram0_run0 := by decide +kernel

theorem box22706_15_gram0_run : box22706_15_start.bind (run row22706Orientation.signs 11 0x50315021213032102153857154715371735185312130) = box22706_15_gram0_run0 :=
  box22706_15_gram0_run0_eq

def box22706_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram0_run0 0 0 4 5 (110502101559669) false).map Grid.toRows)
def box22706_15_gram0_left : Option (Grid 12) := box22706_15_gram0_leftRows.map Grid.ofRows
theorem box22706_15_gram0_left_eq : splitChild? row22706Orientation.signs box22706_15_gram0_run0 0 0 4 5 (110502101559669) false = box22706_15_gram0_left := by decide +kernel

def box22706_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram0_run0 0 0 4 5 (110502101559669) true).map Grid.toRows)
def box22706_15_gram0_right : Option (Grid 12) := box22706_15_gram0_rightRows.map Grid.ofRows
theorem box22706_15_gram0_right_eq : splitChild? row22706Orientation.signs box22706_15_gram0_run0 0 0 4 5 (110502101559669) true = box22706_15_gram0_right := by decide +kernel

def box22706_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram0_left.bind (run row22706Orientation.signs 5 0x2130321095a421533210))).map Grid.toRows)
def box22706_15_gram1_run0 : Option (Grid 12) := box22706_15_gram1_run0Rows.map Grid.ofRows
theorem box22706_15_gram1_run0_eq : (box22706_15_gram0_left.bind (run row22706Orientation.signs 5 0x2130321095a421533210)) = box22706_15_gram1_run0 := by decide +kernel

theorem box22706_15_gram1_run : box22706_15_gram0_left.bind (run row22706Orientation.signs 5 0x2130321095a421533210) = box22706_15_gram1_run0 :=
  box22706_15_gram1_run0_eq

def box22706_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram1_run0 0 0 4 5 (72127992568280) false).map Grid.toRows)
def box22706_15_gram1_left : Option (Grid 12) := box22706_15_gram1_leftRows.map Grid.ofRows
theorem box22706_15_gram1_left_eq : splitChild? row22706Orientation.signs box22706_15_gram1_run0 0 0 4 5 (72127992568280) false = box22706_15_gram1_left := by decide +kernel

def box22706_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram1_run0 0 0 4 5 (72127992568280) true).map Grid.toRows)
def box22706_15_gram1_right : Option (Grid 12) := box22706_15_gram1_rightRows.map Grid.ofRows
theorem box22706_15_gram1_right_eq : splitChild? row22706Orientation.signs box22706_15_gram1_run0 0 0 4 5 (72127992568280) true = box22706_15_gram1_right := by decide +kernel

def box22706_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram1_right.bind (run row22706Orientation.signs 1 0xa154))).map Grid.toRows)
def box22706_15_gram3_run0 : Option (Grid 12) := box22706_15_gram3_run0Rows.map Grid.ofRows
theorem box22706_15_gram3_run0_eq : (box22706_15_gram1_right.bind (run row22706Orientation.signs 1 0xa154)) = box22706_15_gram3_run0 := by decide +kernel

theorem box22706_15_gram3_run : box22706_15_gram1_right.bind (run row22706Orientation.signs 1 0xa154) = box22706_15_gram3_run0 :=
  box22706_15_gram3_run0_eq

def box22706_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram3_run0 0 0 0 5 (181427897104867) false).map Grid.toRows)
def box22706_15_gram3_left : Option (Grid 12) := box22706_15_gram3_leftRows.map Grid.ofRows
theorem box22706_15_gram3_left_eq : splitChild? row22706Orientation.signs box22706_15_gram3_run0 0 0 0 5 (181427897104867) false = box22706_15_gram3_left := by decide +kernel

def box22706_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram3_run0 0 0 0 5 (181427897104867) true).map Grid.toRows)
def box22706_15_gram3_right : Option (Grid 12) := box22706_15_gram3_rightRows.map Grid.ofRows
theorem box22706_15_gram3_right_eq : splitChild? row22706Orientation.signs box22706_15_gram3_run0 0 0 0 5 (181427897104867) true = box22706_15_gram3_right := by decide +kernel

theorem box22706_15_gram7_run : box22706_15_gram3_right.bind (run row22706Orientation.signs 0 0x0) = box22706_15_gram3_right :=
  run_from_zero row22706Orientation.signs 0 box22706_15_gram3_right

def box22706_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram3_right 0 0 4 5 (91315047063974) false).map Grid.toRows)
def box22706_15_gram7_left : Option (Grid 12) := box22706_15_gram7_leftRows.map Grid.ofRows
theorem box22706_15_gram7_left_eq : splitChild? row22706Orientation.signs box22706_15_gram3_right 0 0 4 5 (91315047063974) false = box22706_15_gram7_left := by decide +kernel

def box22706_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram3_right 0 0 4 5 (91315047063974) true).map Grid.toRows)
def box22706_15_gram7_right : Option (Grid 12) := box22706_15_gram7_rightRows.map Grid.ofRows
theorem box22706_15_gram7_right_eq : splitChild? row22706Orientation.signs box22706_15_gram3_right 0 0 4 5 (91315047063974) true = box22706_15_gram7_right := by decide +kernel

def box22706_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram7_left.bind (run row22706Orientation.signs 4 0xa3414375a1547532))).map Grid.toRows)
def box22706_15_gram8_run0 : Option (Grid 12) := box22706_15_gram8_run0Rows.map Grid.ofRows
theorem box22706_15_gram8_run0_eq : (box22706_15_gram7_left.bind (run row22706Orientation.signs 4 0xa3414375a1547532)) = box22706_15_gram8_run0 := by decide +kernel

theorem box22706_15_gram8_run : box22706_15_gram7_left.bind (run row22706Orientation.signs 4 0xa3414375a1547532) = box22706_15_gram8_run0 :=
  box22706_15_gram8_run0_eq

def box22706_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram8_run0 0 0 0 5 (195563377377153) false).map Grid.toRows)
def box22706_15_gram8_left : Option (Grid 12) := box22706_15_gram8_leftRows.map Grid.ofRows
theorem box22706_15_gram8_left_eq : splitChild? row22706Orientation.signs box22706_15_gram8_run0 0 0 0 5 (195563377377153) false = box22706_15_gram8_left := by decide +kernel

def box22706_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram8_run0 0 0 0 5 (195563377377153) true).map Grid.toRows)
def box22706_15_gram8_right : Option (Grid 12) := box22706_15_gram8_rightRows.map Grid.ofRows
theorem box22706_15_gram8_right_eq : splitChild? row22706Orientation.signs box22706_15_gram8_run0 0 0 0 5 (195563377377153) true = box22706_15_gram8_right := by decide +kernel

def box22706_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram8_right.bind (run row22706Orientation.signs 4 0xa732a253a3515310))).map Grid.toRows)
def box22706_15_gram16_run0 : Option (Grid 12) := box22706_15_gram16_run0Rows.map Grid.ofRows
theorem box22706_15_gram16_run0_eq : (box22706_15_gram8_right.bind (run row22706Orientation.signs 4 0xa732a253a3515310)) = box22706_15_gram16_run0 := by decide +kernel

theorem box22706_15_gram16_run : box22706_15_gram8_right.bind (run row22706Orientation.signs 4 0xa732a253a3515310) = box22706_15_gram16_run0 :=
  box22706_15_gram16_run0_eq

def box22706_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram16_run0 0 0 4 5 (81721519816127) false).map Grid.toRows)
def box22706_15_gram16_left : Option (Grid 12) := box22706_15_gram16_leftRows.map Grid.ofRows
theorem box22706_15_gram16_left_eq : splitChild? row22706Orientation.signs box22706_15_gram16_run0 0 0 4 5 (81721519816127) false = box22706_15_gram16_left := by decide +kernel

def box22706_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram16_run0 0 0 4 5 (81721519816127) true).map Grid.toRows)
def box22706_15_gram16_right : Option (Grid 12) := box22706_15_gram16_rightRows.map Grid.ofRows
theorem box22706_15_gram16_right_eq : splitChild? row22706Orientation.signs box22706_15_gram16_run0 0 0 4 5 (81721519816127) true = box22706_15_gram16_right := by decide +kernel

def box22706_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram16_left.bind (run row22706Orientation.signs 30 0xb29690a3b9a26052a9406540b296b9a2b29690a38073b9a26490a940b2a670a4a75492a390a3a25332a0a690a94090a3a253a051a341a15443514051))).map Grid.toRows)
def box22706_15_gram17_run0 : Option (Grid 12) := box22706_15_gram17_run0Rows.map Grid.ofRows
theorem box22706_15_gram17_run0_eq : (box22706_15_gram16_left.bind (run row22706Orientation.signs 30 0xb29690a3b9a26052a9406540b296b9a2b29690a38073b9a26490a940b2a670a4a75492a390a3a25332a0a690a94090a3a253a051a341a15443514051)) = box22706_15_gram17_run0 := by decide +kernel

theorem box22706_15_gram17_run : box22706_15_gram16_left.bind (run row22706Orientation.signs 30 0xb29690a3b9a26052a9406540b296b9a2b29690a38073b9a26490a940b2a670a4a75492a390a3a25332a0a690a94090a3a253a051a341a15443514051) = box22706_15_gram17_run0 :=
  box22706_15_gram17_run0_eq

def box22706_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram17_run0 0 0 0 5 (202631117513296) false).map Grid.toRows)
def box22706_15_gram17_left : Option (Grid 12) := box22706_15_gram17_leftRows.map Grid.ofRows
theorem box22706_15_gram17_left_eq : splitChild? row22706Orientation.signs box22706_15_gram17_run0 0 0 0 5 (202631117513296) false = box22706_15_gram17_left := by decide +kernel

def box22706_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram17_run0 0 0 0 5 (202631117513296) true).map Grid.toRows)
def box22706_15_gram17_right : Option (Grid 12) := box22706_15_gram17_rightRows.map Grid.ofRows
theorem box22706_15_gram17_right_eq : splitChild? row22706Orientation.signs box22706_15_gram17_run0 0 0 0 5 (202631117513296) true = box22706_15_gram17_right := by decide +kernel

def box22706_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram17_right.bind (run row22706Orientation.signs 32 0x95626052753264906540b296735492a390a3b9a260527532a940b29692a390a3b9a2a940b29692a390a3a253b9a2a34132a06490a940a3514351a0514051215065405310))).map Grid.toRows)
def box22706_15_gram21_run0 : Option (Grid 12) := box22706_15_gram21_run0Rows.map Grid.ofRows
theorem box22706_15_gram21_run0_eq : (box22706_15_gram17_right.bind (run row22706Orientation.signs 32 0x95626052753264906540b296735492a390a3b9a260527532a940b29692a390a3b9a2a940b29692a390a3a253b9a2a34132a06490a940a3514351a0514051215065405310)) = box22706_15_gram21_run0 := by decide +kernel

def box22706_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram21_run0.bind (run row22706Orientation.signs 2 0x95626052))).map Grid.toRows)
def box22706_15_gram21_run32 : Option (Grid 12) := box22706_15_gram21_run32Rows.map Grid.ofRows
theorem box22706_15_gram21_run32_eq : (box22706_15_gram21_run0.bind (run row22706Orientation.signs 2 0x95626052)) = box22706_15_gram21_run32 := by decide +kernel

theorem box22706_15_gram21_run : box22706_15_gram17_right.bind (run row22706Orientation.signs 34 0x95626052753264906540b296735492a390a3b9a260527532a940b29692a390a3b9a2a940b29692a390a3a253b9a2a34132a06490a940a3514351a0514051215065405310) = box22706_15_gram21_run32 :=
  run_from_eq row22706Orientation.signs 32 2 0x95626052753264906540b296735492a390a3b9a260527532a940b29692a390a3b9a2a940b29692a390a3a253b9a2a34132a06490a940a3514351a0514051215065405310 box22706_15_gram21_run0_eq (box22706_15_gram21_run32_eq)

def box22706_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram21_run32 0 0 4 5 (76924756192203) false).map Grid.toRows)
def box22706_15_gram21_left : Option (Grid 12) := box22706_15_gram21_leftRows.map Grid.ofRows
theorem box22706_15_gram21_left_eq : splitChild? row22706Orientation.signs box22706_15_gram21_run32 0 0 4 5 (76924756192203) false = box22706_15_gram21_left := by decide +kernel

def box22706_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram21_run32 0 0 4 5 (76924756192203) true).map Grid.toRows)
def box22706_15_gram21_right : Option (Grid 12) := box22706_15_gram21_rightRows.map Grid.ofRows
theorem box22706_15_gram21_right_eq : splitChild? row22706Orientation.signs box22706_15_gram21_run32 0 0 4 5 (76924756192203) true = box22706_15_gram21_right := by decide +kernel

def box22706_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram21_right.bind (run row22706Orientation.signs 32 0xb29671a4a754735492a390a36193b9a263a2b1a261526052a73275326490a940a6406540b296915492a390a3a2532153b9a295626352605232a06490a9406540b29692a390a3a253b9a2a051a34132a06490a9407354a154a054914343514051))).map Grid.toRows)
def box22706_15_gram23_run0 : Option (Grid 12) := box22706_15_gram23_run0Rows.map Grid.ofRows
theorem box22706_15_gram23_run0_eq : (box22706_15_gram21_right.bind (run row22706Orientation.signs 32 0xb29671a4a754735492a390a36193b9a263a2b1a261526052a73275326490a940a6406540b296915492a390a3a2532153b9a295626352605232a06490a9406540b29692a390a3a253b9a2a051a34132a06490a9407354a154a054914343514051)) = box22706_15_gram23_run0 := by decide +kernel

def box22706_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram23_run0.bind (run row22706Orientation.signs 16 0xb29671a4a754735492a390a36193b9a263a2b1a261526052a73275326490a940))).map Grid.toRows)
def box22706_15_gram23_run32 : Option (Grid 12) := box22706_15_gram23_run32Rows.map Grid.ofRows
theorem box22706_15_gram23_run32_eq : (box22706_15_gram23_run0.bind (run row22706Orientation.signs 16 0xb29671a4a754735492a390a36193b9a263a2b1a261526052a73275326490a940)) = box22706_15_gram23_run32 := by decide +kernel

theorem box22706_15_gram23_run : box22706_15_gram21_right.bind (run row22706Orientation.signs 48 0xb29671a4a754735492a390a36193b9a263a2b1a261526052a73275326490a940a6406540b296915492a390a3a2532153b9a295626352605232a06490a9406540b29692a390a3a253b9a2a051a34132a06490a9407354a154a054914343514051) = box22706_15_gram23_run32 :=
  run_from_eq row22706Orientation.signs 32 16 0xb29671a4a754735492a390a36193b9a263a2b1a261526052a73275326490a940a6406540b296915492a390a3a2532153b9a295626352605232a06490a9406540b29692a390a3a253b9a2a051a34132a06490a9407354a154a054914343514051 box22706_15_gram23_run0_eq (box22706_15_gram23_run32_eq)

def box22706_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram23_run32 0 0 0 5 (206164987581367) false).map Grid.toRows)
def box22706_15_gram23_left : Option (Grid 12) := box22706_15_gram23_leftRows.map Grid.ofRows
theorem box22706_15_gram23_left_eq : splitChild? row22706Orientation.signs box22706_15_gram23_run32 0 0 0 5 (206164987581367) false = box22706_15_gram23_left := by decide +kernel

def box22706_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram23_run32 0 0 0 5 (206164987581367) true).map Grid.toRows)
def box22706_15_gram23_right : Option (Grid 12) := box22706_15_gram23_rightRows.map Grid.ofRows
theorem box22706_15_gram23_right_eq : splitChild? row22706Orientation.signs box22706_15_gram23_run32 0 0 0 5 (206164987581367) true = box22706_15_gram23_right := by decide +kernel

def box22706_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram16_right.bind (run row22706Orientation.signs 6 0x807370a4a754a05164904051))).map Grid.toRows)
def box22706_15_gram28_run0 : Option (Grid 12) := box22706_15_gram28_run0Rows.map Grid.ofRows
theorem box22706_15_gram28_run0_eq : (box22706_15_gram16_right.bind (run row22706Orientation.signs 6 0x807370a4a754a05164904051)) = box22706_15_gram28_run0 := by decide +kernel

theorem box22706_15_gram28_run : box22706_15_gram16_right.bind (run row22706Orientation.signs 6 0x807370a4a754a05164904051) = box22706_15_gram28_run0 :=
  box22706_15_gram28_run0_eq

def box22706_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram28_run0 0 0 0 5 (202631117513296) false).map Grid.toRows)
def box22706_15_gram28_left : Option (Grid 12) := box22706_15_gram28_leftRows.map Grid.ofRows
theorem box22706_15_gram28_left_eq : splitChild? row22706Orientation.signs box22706_15_gram28_run0 0 0 0 5 (202631117513296) false = box22706_15_gram28_left := by decide +kernel

def box22706_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram28_run0 0 0 0 5 (202631117513296) true).map Grid.toRows)
def box22706_15_gram28_right : Option (Grid 12) := box22706_15_gram28_rightRows.map Grid.ofRows
theorem box22706_15_gram28_right_eq : splitChild? row22706Orientation.signs box22706_15_gram28_run0 0 0 0 5 (202631117513296) true = box22706_15_gram28_right := by decide +kernel

def box22706_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram7_right.bind (run row22706Orientation.signs 4 0xa341649043514051))).map Grid.toRows)
def box22706_15_gram47_run0 : Option (Grid 12) := box22706_15_gram47_run0Rows.map Grid.ofRows
theorem box22706_15_gram47_run0_eq : (box22706_15_gram7_right.bind (run row22706Orientation.signs 4 0xa341649043514051)) = box22706_15_gram47_run0 := by decide +kernel

theorem box22706_15_gram47_run : box22706_15_gram7_right.bind (run row22706Orientation.signs 4 0xa341649043514051) = box22706_15_gram47_run0 :=
  box22706_15_gram47_run0_eq

def box22706_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram47_run0 0 0 0 5 (195563377377153) false).map Grid.toRows)
def box22706_15_gram47_left : Option (Grid 12) := box22706_15_gram47_leftRows.map Grid.ofRows
theorem box22706_15_gram47_left_eq : splitChild? row22706Orientation.signs box22706_15_gram47_run0 0 0 0 5 (195563377377153) false = box22706_15_gram47_left := by decide +kernel

def box22706_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram47_run0 0 0 0 5 (195563377377153) true).map Grid.toRows)
def box22706_15_gram47_right : Option (Grid 12) := box22706_15_gram47_rightRows.map Grid.ofRows
theorem box22706_15_gram47_right_eq : splitChild? row22706Orientation.signs box22706_15_gram47_run0 0 0 0 5 (195563377377153) true = box22706_15_gram47_right := by decide +kernel

def box22706_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram47_left.bind (run row22706Orientation.signs 7 0x6490a75360527532805165405310))).map Grid.toRows)
def box22706_15_gram48_run0 : Option (Grid 12) := box22706_15_gram48_run0Rows.map Grid.ofRows
theorem box22706_15_gram48_run0_eq : (box22706_15_gram47_left.bind (run row22706Orientation.signs 7 0x6490a75360527532805165405310)) = box22706_15_gram48_run0 := by decide +kernel

theorem box22706_15_gram48_run : box22706_15_gram47_left.bind (run row22706Orientation.signs 7 0x6490a75360527532805165405310) = box22706_15_gram48_run0 :=
  box22706_15_gram48_run0_eq

def box22706_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram48_run0 0 0 4 5 (100908574311821) false).map Grid.toRows)
def box22706_15_gram48_left : Option (Grid 12) := box22706_15_gram48_leftRows.map Grid.ofRows
theorem box22706_15_gram48_left_eq : splitChild? row22706Orientation.signs box22706_15_gram48_run0 0 0 4 5 (100908574311821) false = box22706_15_gram48_left := by decide +kernel

def box22706_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram48_run0 0 0 4 5 (100908574311821) true).map Grid.toRows)
def box22706_15_gram48_right : Option (Grid 12) := box22706_15_gram48_rightRows.map Grid.ofRows
theorem box22706_15_gram48_right_eq : splitChild? row22706Orientation.signs box22706_15_gram48_run0 0 0 4 5 (100908574311821) true = box22706_15_gram48_right := by decide +kernel

def box22706_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram47_right.bind (run row22706Orientation.signs 6 0xa7537532a351a05132505310))).map Grid.toRows)
def box22706_15_gram67_run0 : Option (Grid 12) := box22706_15_gram67_run0Rows.map Grid.ofRows
theorem box22706_15_gram67_run0_eq : (box22706_15_gram47_right.bind (run row22706Orientation.signs 6 0xa7537532a351a05132505310)) = box22706_15_gram67_run0 := by decide +kernel

theorem box22706_15_gram67_run : box22706_15_gram47_right.bind (run row22706Orientation.signs 6 0xa7537532a351a05132505310) = box22706_15_gram67_run0 :=
  box22706_15_gram67_run0_eq

def box22706_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram67_run0 0 0 4 5 (100908574311821) false).map Grid.toRows)
def box22706_15_gram67_left : Option (Grid 12) := box22706_15_gram67_leftRows.map Grid.ofRows
theorem box22706_15_gram67_left_eq : splitChild? row22706Orientation.signs box22706_15_gram67_run0 0 0 4 5 (100908574311821) false = box22706_15_gram67_left := by decide +kernel

def box22706_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram67_run0 0 0 4 5 (100908574311821) true).map Grid.toRows)
def box22706_15_gram67_right : Option (Grid 12) := box22706_15_gram67_rightRows.map Grid.ofRows
theorem box22706_15_gram67_right_eq : splitChild? row22706Orientation.signs box22706_15_gram67_run0 0 0 4 5 (100908574311821) true = box22706_15_gram67_right := by decide +kernel

theorem box22706_15_gram68_run : box22706_15_gram67_left.bind (run row22706Orientation.signs 0 0x0) = box22706_15_gram67_left :=
  run_from_zero row22706Orientation.signs 0 box22706_15_gram67_left

def box22706_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram67_left 0 0 0 5 (202631117513296) false).map Grid.toRows)
def box22706_15_gram68_left : Option (Grid 12) := box22706_15_gram68_leftRows.map Grid.ofRows
theorem box22706_15_gram68_left_eq : splitChild? row22706Orientation.signs box22706_15_gram67_left 0 0 0 5 (202631117513296) false = box22706_15_gram68_left := by decide +kernel

def box22706_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram67_left 0 0 0 5 (202631117513296) true).map Grid.toRows)
def box22706_15_gram68_right : Option (Grid 12) := box22706_15_gram68_rightRows.map Grid.ofRows
theorem box22706_15_gram68_right_eq : splitChild? row22706Orientation.signs box22706_15_gram67_left 0 0 0 5 (202631117513296) true = box22706_15_gram68_right := by decide +kernel

def box22706_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram67_right.bind (run row22706Orientation.signs 4 0x807370a4a754a054))).map Grid.toRows)
def box22706_15_gram83_run0 : Option (Grid 12) := box22706_15_gram83_run0Rows.map Grid.ofRows
theorem box22706_15_gram83_run0_eq : (box22706_15_gram67_right.bind (run row22706Orientation.signs 4 0x807370a4a754a054)) = box22706_15_gram83_run0 := by decide +kernel

theorem box22706_15_gram83_run : box22706_15_gram67_right.bind (run row22706Orientation.signs 4 0x807370a4a754a054) = box22706_15_gram83_run0 :=
  box22706_15_gram83_run0_eq

def box22706_15_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram83_run0 0 0 0 5 (202631117513296) false).map Grid.toRows)
def box22706_15_gram83_left : Option (Grid 12) := box22706_15_gram83_leftRows.map Grid.ofRows
theorem box22706_15_gram83_left_eq : splitChild? row22706Orientation.signs box22706_15_gram83_run0 0 0 0 5 (202631117513296) false = box22706_15_gram83_left := by decide +kernel

def box22706_15_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram83_run0 0 0 0 5 (202631117513296) true).map Grid.toRows)
def box22706_15_gram83_right : Option (Grid 12) := box22706_15_gram83_rightRows.map Grid.ofRows
theorem box22706_15_gram83_right_eq : splitChild? row22706Orientation.signs box22706_15_gram83_run0 0 0 0 5 (202631117513296) true = box22706_15_gram83_right := by decide +kernel

def box22706_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram83_right.bind (run row22706Orientation.signs 1 0x5310))).map Grid.toRows)
def box22706_15_gram91_run0 : Option (Grid 12) := box22706_15_gram91_run0Rows.map Grid.ofRows
theorem box22706_15_gram91_run0_eq : (box22706_15_gram83_right.bind (run row22706Orientation.signs 1 0x5310)) = box22706_15_gram91_run0 := by decide +kernel

theorem box22706_15_gram91_run : box22706_15_gram83_right.bind (run row22706Orientation.signs 1 0x5310) = box22706_15_gram91_run0 :=
  box22706_15_gram91_run0_eq

def box22706_15_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram91_run0 0 0 4 5 (105705337935745) false).map Grid.toRows)
def box22706_15_gram91_left : Option (Grid 12) := box22706_15_gram91_leftRows.map Grid.ofRows
theorem box22706_15_gram91_left_eq : splitChild? row22706Orientation.signs box22706_15_gram91_run0 0 0 4 5 (105705337935745) false = box22706_15_gram91_left := by decide +kernel

def box22706_15_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram91_run0 0 0 4 5 (105705337935745) true).map Grid.toRows)
def box22706_15_gram91_right : Option (Grid 12) := box22706_15_gram91_rightRows.map Grid.ofRows
theorem box22706_15_gram91_right_eq : splitChild? row22706Orientation.signs box22706_15_gram91_run0 0 0 4 5 (105705337935745) true = box22706_15_gram91_right := by decide +kernel

def box22706_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram0_right.bind (run row22706Orientation.signs 19 0xa142215340513210548791408430213032104375215375324051439021303210215321303210))).map Grid.toRows)
def box22706_15_gram100_run0 : Option (Grid 12) := box22706_15_gram100_run0Rows.map Grid.ofRows
theorem box22706_15_gram100_run0_eq : (box22706_15_gram0_right.bind (run row22706Orientation.signs 19 0xa142215340513210548791408430213032104375215375324051439021303210215321303210)) = box22706_15_gram100_run0 := by decide +kernel

theorem box22706_15_gram100_run : box22706_15_gram0_right.bind (run row22706Orientation.signs 19 0xa142215340513210548791408430213032104375215375324051439021303210215321303210) = box22706_15_gram100_run0 :=
  box22706_15_gram100_run0_eq

def box22706_15_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram100_run0 0 0 4 5 (144903180253703) false).map Grid.toRows)
def box22706_15_gram100_left : Option (Grid 12) := box22706_15_gram100_leftRows.map Grid.ofRows
theorem box22706_15_gram100_left_eq : splitChild? row22706Orientation.signs box22706_15_gram100_run0 0 0 4 5 (144903180253703) false = box22706_15_gram100_left := by decide +kernel

def box22706_15_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram100_run0 0 0 4 5 (144903180253703) true).map Grid.toRows)
def box22706_15_gram100_right : Option (Grid 12) := box22706_15_gram100_rightRows.map Grid.ofRows
theorem box22706_15_gram100_right_eq : splitChild? row22706Orientation.signs box22706_15_gram100_run0 0 0 4 5 (144903180253703) true = box22706_15_gram100_right := by decide +kernel

def box22706_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram100_left.bind (run row22706Orientation.signs 5 0x6490a15440519541a341))).map Grid.toRows)
def box22706_15_gram101_run0 : Option (Grid 12) := box22706_15_gram101_run0Rows.map Grid.ofRows
theorem box22706_15_gram101_run0_eq : (box22706_15_gram100_left.bind (run row22706Orientation.signs 5 0x6490a15440519541a341)) = box22706_15_gram101_run0 := by decide +kernel

theorem box22706_15_gram101_run : box22706_15_gram100_left.bind (run row22706Orientation.signs 5 0x6490a15440519541a341) = box22706_15_gram101_run0 :=
  box22706_15_gram101_run0_eq

def box22706_15_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram101_run0 0 0 0 5 (181427897104867) false).map Grid.toRows)
def box22706_15_gram101_left : Option (Grid 12) := box22706_15_gram101_leftRows.map Grid.ofRows
theorem box22706_15_gram101_left_eq : splitChild? row22706Orientation.signs box22706_15_gram101_run0 0 0 0 5 (181427897104867) false = box22706_15_gram101_left := by decide +kernel

def box22706_15_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram101_run0 0 0 0 5 (181427897104867) true).map Grid.toRows)
def box22706_15_gram101_right : Option (Grid 12) := box22706_15_gram101_rightRows.map Grid.ofRows
theorem box22706_15_gram101_right_eq : splitChild? row22706Orientation.signs box22706_15_gram101_run0 0 0 0 5 (181427897104867) true = box22706_15_gram101_right := by decide +kernel

def box22706_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram101_right.bind (run row22706Orientation.signs 1 0xa051))).map Grid.toRows)
def box22706_15_gram105_run0 : Option (Grid 12) := box22706_15_gram105_run0Rows.map Grid.ofRows
theorem box22706_15_gram105_run0_eq : (box22706_15_gram101_right.bind (run row22706Orientation.signs 1 0xa051)) = box22706_15_gram105_run0 := by decide +kernel

theorem box22706_15_gram105_run : box22706_15_gram101_right.bind (run row22706Orientation.signs 1 0xa051) = box22706_15_gram105_run0 :=
  box22706_15_gram105_run0_eq

def box22706_15_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram105_run0 0 0 4 5 (127702640906686) false).map Grid.toRows)
def box22706_15_gram105_left : Option (Grid 12) := box22706_15_gram105_leftRows.map Grid.ofRows
theorem box22706_15_gram105_left_eq : splitChild? row22706Orientation.signs box22706_15_gram105_run0 0 0 4 5 (127702640906686) false = box22706_15_gram105_left := by decide +kernel

def box22706_15_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram105_run0 0 0 4 5 (127702640906686) true).map Grid.toRows)
def box22706_15_gram105_right : Option (Grid 12) := box22706_15_gram105_rightRows.map Grid.ofRows
theorem box22706_15_gram105_right_eq : splitChild? row22706Orientation.signs box22706_15_gram105_run0 0 0 4 5 (127702640906686) true = box22706_15_gram105_right := by decide +kernel

def box22706_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram105_left.bind (run row22706Orientation.signs 3 0xa341a1544351))).map Grid.toRows)
def box22706_15_gram106_run0 : Option (Grid 12) := box22706_15_gram106_run0Rows.map Grid.ofRows
theorem box22706_15_gram106_run0_eq : (box22706_15_gram105_left.bind (run row22706Orientation.signs 3 0xa341a1544351)) = box22706_15_gram106_run0 := by decide +kernel

theorem box22706_15_gram106_run : box22706_15_gram105_left.bind (run row22706Orientation.signs 3 0xa341a1544351) = box22706_15_gram106_run0 :=
  box22706_15_gram106_run0_eq

def box22706_15_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram106_run0 0 0 0 5 (195563377377153) false).map Grid.toRows)
def box22706_15_gram106_left : Option (Grid 12) := box22706_15_gram106_leftRows.map Grid.ofRows
theorem box22706_15_gram106_left_eq : splitChild? row22706Orientation.signs box22706_15_gram106_run0 0 0 0 5 (195563377377153) false = box22706_15_gram106_left := by decide +kernel

def box22706_15_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram106_run0 0 0 0 5 (195563377377153) true).map Grid.toRows)
def box22706_15_gram106_right : Option (Grid 12) := box22706_15_gram106_rightRows.map Grid.ofRows
theorem box22706_15_gram106_right_eq : splitChild? row22706Orientation.signs box22706_15_gram106_run0 0 0 0 5 (195563377377153) true = box22706_15_gram106_right := by decide +kernel

def box22706_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram106_left.bind (run row22706Orientation.signs 7 0x6490a7436052a351805165405310))).map Grid.toRows)
def box22706_15_gram107_run0 : Option (Grid 12) := box22706_15_gram107_run0Rows.map Grid.ofRows
theorem box22706_15_gram107_run0_eq : (box22706_15_gram106_left.bind (run row22706Orientation.signs 7 0x6490a7436052a351805165405310)) = box22706_15_gram107_run0 := by decide +kernel

theorem box22706_15_gram107_run : box22706_15_gram106_left.bind (run row22706Orientation.signs 7 0x6490a7436052a351805165405310) = box22706_15_gram107_run0 :=
  box22706_15_gram107_run0_eq

def box22706_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram107_run0 0 0 4 5 (119102371233177) false).map Grid.toRows)
def box22706_15_gram107_left : Option (Grid 12) := box22706_15_gram107_leftRows.map Grid.ofRows
theorem box22706_15_gram107_left_eq : splitChild? row22706Orientation.signs box22706_15_gram107_run0 0 0 4 5 (119102371233177) false = box22706_15_gram107_left := by decide +kernel

def box22706_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram107_run0 0 0 4 5 (119102371233177) true).map Grid.toRows)
def box22706_15_gram107_right : Option (Grid 12) := box22706_15_gram107_rightRows.map Grid.ofRows
theorem box22706_15_gram107_right_eq : splitChild? row22706Orientation.signs box22706_15_gram107_run0 0 0 4 5 (119102371233177) true = box22706_15_gram107_right := by decide +kernel

def box22706_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram106_right.bind (run row22706Orientation.signs 3 0x7532a3515310))).map Grid.toRows)
def box22706_15_gram124_run0 : Option (Grid 12) := box22706_15_gram124_run0Rows.map Grid.ofRows
theorem box22706_15_gram124_run0_eq : (box22706_15_gram106_right.bind (run row22706Orientation.signs 3 0x7532a3515310)) = box22706_15_gram124_run0 := by decide +kernel

theorem box22706_15_gram124_run : box22706_15_gram106_right.bind (run row22706Orientation.signs 3 0x7532a3515310) = box22706_15_gram124_run0 :=
  box22706_15_gram124_run0_eq

def box22706_15_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram124_run0 0 0 4 5 (119102371233177) false).map Grid.toRows)
def box22706_15_gram124_left : Option (Grid 12) := box22706_15_gram124_leftRows.map Grid.ofRows
theorem box22706_15_gram124_left_eq : splitChild? row22706Orientation.signs box22706_15_gram124_run0 0 0 4 5 (119102371233177) false = box22706_15_gram124_left := by decide +kernel

def box22706_15_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram124_run0 0 0 4 5 (119102371233177) true).map Grid.toRows)
def box22706_15_gram124_right : Option (Grid 12) := box22706_15_gram124_rightRows.map Grid.ofRows
theorem box22706_15_gram124_right_eq : splitChild? row22706Orientation.signs box22706_15_gram124_run0 0 0 4 5 (119102371233177) true = box22706_15_gram124_right := by decide +kernel

def box22706_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram124_left.bind (run row22706Orientation.signs 7 0x807370a4a754a154a054a7434051))).map Grid.toRows)
def box22706_15_gram125_run0 : Option (Grid 12) := box22706_15_gram125_run0Rows.map Grid.ofRows
theorem box22706_15_gram125_run0_eq : (box22706_15_gram124_left.bind (run row22706Orientation.signs 7 0x807370a4a754a154a054a7434051)) = box22706_15_gram125_run0 := by decide +kernel

theorem box22706_15_gram125_run : box22706_15_gram124_left.bind (run row22706Orientation.signs 7 0x807370a4a754a154a054a7434051) = box22706_15_gram125_run0 :=
  box22706_15_gram125_run0_eq

def box22706_15_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram125_run0 0 0 0 5 (202631117513296) false).map Grid.toRows)
def box22706_15_gram125_left : Option (Grid 12) := box22706_15_gram125_leftRows.map Grid.ofRows
theorem box22706_15_gram125_left_eq : splitChild? row22706Orientation.signs box22706_15_gram125_run0 0 0 0 5 (202631117513296) false = box22706_15_gram125_left := by decide +kernel

def box22706_15_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram125_run0 0 0 0 5 (202631117513296) true).map Grid.toRows)
def box22706_15_gram125_right : Option (Grid 12) := box22706_15_gram125_rightRows.map Grid.ofRows
theorem box22706_15_gram125_right_eq : splitChild? row22706Orientation.signs box22706_15_gram125_run0 0 0 0 5 (202631117513296) true = box22706_15_gram125_right := by decide +kernel

def box22706_15_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram124_right.bind (run row22706Orientation.signs 8 0x807370a4a754a743a351a051a1544051))).map Grid.toRows)
def box22706_15_gram140_run0 : Option (Grid 12) := box22706_15_gram140_run0Rows.map Grid.ofRows
theorem box22706_15_gram140_run0_eq : (box22706_15_gram124_right.bind (run row22706Orientation.signs 8 0x807370a4a754a743a351a051a1544051)) = box22706_15_gram140_run0 := by decide +kernel

theorem box22706_15_gram140_run : box22706_15_gram124_right.bind (run row22706Orientation.signs 8 0x807370a4a754a743a351a051a1544051) = box22706_15_gram140_run0 :=
  box22706_15_gram140_run0_eq

def box22706_15_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram140_run0 0 0 0 5 (202631117513296) false).map Grid.toRows)
def box22706_15_gram140_left : Option (Grid 12) := box22706_15_gram140_leftRows.map Grid.ofRows
theorem box22706_15_gram140_left_eq : splitChild? row22706Orientation.signs box22706_15_gram140_run0 0 0 0 5 (202631117513296) false = box22706_15_gram140_left := by decide +kernel

def box22706_15_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram140_run0 0 0 0 5 (202631117513296) true).map Grid.toRows)
def box22706_15_gram140_right : Option (Grid 12) := box22706_15_gram140_rightRows.map Grid.ofRows
theorem box22706_15_gram140_right_eq : splitChild? row22706Orientation.signs box22706_15_gram140_run0 0 0 0 5 (202631117513296) true = box22706_15_gram140_right := by decide +kernel

def box22706_15_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram105_right.bind (run row22706Orientation.signs 1 0xa240))).map Grid.toRows)
def box22706_15_gram155_run0 : Option (Grid 12) := box22706_15_gram155_run0Rows.map Grid.ofRows
theorem box22706_15_gram155_run0_eq : (box22706_15_gram105_right.bind (run row22706Orientation.signs 1 0xa240)) = box22706_15_gram155_run0 := by decide +kernel

theorem box22706_15_gram155_run : box22706_15_gram105_right.bind (run row22706Orientation.signs 1 0xa240) = box22706_15_gram155_run0 :=
  box22706_15_gram155_run0_eq

def box22706_15_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram155_run0 0 0 0 5 (195563377377153) false).map Grid.toRows)
def box22706_15_gram155_left : Option (Grid 12) := box22706_15_gram155_leftRows.map Grid.ofRows
theorem box22706_15_gram155_left_eq : splitChild? row22706Orientation.signs box22706_15_gram155_run0 0 0 0 5 (195563377377153) false = box22706_15_gram155_left := by decide +kernel

def box22706_15_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram155_run0 0 0 0 5 (195563377377153) true).map Grid.toRows)
def box22706_15_gram155_right : Option (Grid 12) := box22706_15_gram155_rightRows.map Grid.ofRows
theorem box22706_15_gram155_right_eq : splitChild? row22706Orientation.signs box22706_15_gram155_run0 0 0 0 5 (195563377377153) true = box22706_15_gram155_right := by decide +kernel

def box22706_15_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram155_left.bind (run row22706Orientation.signs 17 0xa795978575326490a94032109143605273514351a051805140512150954065405310))).map Grid.toRows)
def box22706_15_gram156_run0 : Option (Grid 12) := box22706_15_gram156_run0Rows.map Grid.ofRows
theorem box22706_15_gram156_run0_eq : (box22706_15_gram155_left.bind (run row22706Orientation.signs 17 0xa795978575326490a94032109143605273514351a051805140512150954065405310)) = box22706_15_gram156_run0 := by decide +kernel

theorem box22706_15_gram156_run : box22706_15_gram155_left.bind (run row22706Orientation.signs 17 0xa795978575326490a94032109143605273514351a051805140512150954065405310) = box22706_15_gram156_run0 :=
  box22706_15_gram156_run0_eq

def box22706_15_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram156_run0 0 0 4 5 (136302910580194) false).map Grid.toRows)
def box22706_15_gram156_left : Option (Grid 12) := box22706_15_gram156_leftRows.map Grid.ofRows
theorem box22706_15_gram156_left_eq : splitChild? row22706Orientation.signs box22706_15_gram156_run0 0 0 4 5 (136302910580194) false = box22706_15_gram156_left := by decide +kernel

def box22706_15_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram156_run0 0 0 4 5 (136302910580194) true).map Grid.toRows)
def box22706_15_gram156_right : Option (Grid 12) := box22706_15_gram156_rightRows.map Grid.ofRows
theorem box22706_15_gram156_right_eq : splitChild? row22706Orientation.signs box22706_15_gram156_run0 0 0 4 5 (136302910580194) true = box22706_15_gram156_right := by decide +kernel

def box22706_15_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram155_right.bind (run row22706Orientation.signs 3 0x914343519540))).map Grid.toRows)
def box22706_15_gram171_run0 : Option (Grid 12) := box22706_15_gram171_run0Rows.map Grid.ofRows
theorem box22706_15_gram171_run0_eq : (box22706_15_gram155_right.bind (run row22706Orientation.signs 3 0x914343519540)) = box22706_15_gram171_run0 := by decide +kernel

theorem box22706_15_gram171_run : box22706_15_gram155_right.bind (run row22706Orientation.signs 3 0x914343519540) = box22706_15_gram171_run0 :=
  box22706_15_gram171_run0_eq

def box22706_15_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram171_run0 0 0 4 5 (136302910580194) false).map Grid.toRows)
def box22706_15_gram171_left : Option (Grid 12) := box22706_15_gram171_leftRows.map Grid.ofRows
theorem box22706_15_gram171_left_eq : splitChild? row22706Orientation.signs box22706_15_gram171_run0 0 0 4 5 (136302910580194) false = box22706_15_gram171_left := by decide +kernel

def box22706_15_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram171_run0 0 0 4 5 (136302910580194) true).map Grid.toRows)
def box22706_15_gram171_right : Option (Grid 12) := box22706_15_gram171_rightRows.map Grid.ofRows
theorem box22706_15_gram171_right_eq : splitChild? row22706Orientation.signs box22706_15_gram171_run0 0 0 4 5 (136302910580194) true = box22706_15_gram171_right := by decide +kernel

def box22706_15_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram171_left.bind (run row22706Orientation.signs 9 0x8073709497859754a354a154435140519541))).map Grid.toRows)
def box22706_15_gram172_run0 : Option (Grid 12) := box22706_15_gram172_run0Rows.map Grid.ofRows
theorem box22706_15_gram172_run0_eq : (box22706_15_gram171_left.bind (run row22706Orientation.signs 9 0x8073709497859754a354a154435140519541)) = box22706_15_gram172_run0 := by decide +kernel

theorem box22706_15_gram172_run : box22706_15_gram171_left.bind (run row22706Orientation.signs 9 0x8073709497859754a354a154435140519541) = box22706_15_gram172_run0 :=
  box22706_15_gram172_run0_eq

def box22706_15_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram172_run0 0 0 0 5 (202631117513296) false).map Grid.toRows)
def box22706_15_gram172_left : Option (Grid 12) := box22706_15_gram172_leftRows.map Grid.ofRows
theorem box22706_15_gram172_left_eq : splitChild? row22706Orientation.signs box22706_15_gram172_run0 0 0 0 5 (202631117513296) false = box22706_15_gram172_left := by decide +kernel

def box22706_15_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram172_run0 0 0 0 5 (202631117513296) true).map Grid.toRows)
def box22706_15_gram172_right : Option (Grid 12) := box22706_15_gram172_rightRows.map Grid.ofRows
theorem box22706_15_gram172_right_eq : splitChild? row22706Orientation.signs box22706_15_gram172_run0 0 0 0 5 (202631117513296) true = box22706_15_gram172_right := by decide +kernel

def box22706_15_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram172_right.bind (run row22706Orientation.signs 15 0xb2836490b4603210b0989853a253a743954390438271a351435121505310))).map Grid.toRows)
def box22706_15_gram180_run0 : Option (Grid 12) := box22706_15_gram180_run0Rows.map Grid.ofRows
theorem box22706_15_gram180_run0_eq : (box22706_15_gram172_right.bind (run row22706Orientation.signs 15 0xb2836490b4603210b0989853a253a743954390438271a351435121505310)) = box22706_15_gram180_run0 := by decide +kernel

theorem box22706_15_gram180_run : box22706_15_gram172_right.bind (run row22706Orientation.signs 15 0xb2836490b4603210b0989853a253a743954390438271a351435121505310) = box22706_15_gram180_run0 :=
  box22706_15_gram180_run0_eq

def box22706_15_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram180_run0 0 0 4 5 (132002775743440) false).map Grid.toRows)
def box22706_15_gram180_left : Option (Grid 12) := box22706_15_gram180_leftRows.map Grid.ofRows
theorem box22706_15_gram180_left_eq : splitChild? row22706Orientation.signs box22706_15_gram180_run0 0 0 4 5 (132002775743440) false = box22706_15_gram180_left := by decide +kernel

def box22706_15_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram180_run0 0 0 4 5 (132002775743440) true).map Grid.toRows)
def box22706_15_gram180_right : Option (Grid 12) := box22706_15_gram180_rightRows.map Grid.ofRows
theorem box22706_15_gram180_right_eq : splitChild? row22706Orientation.signs box22706_15_gram180_run0 0 0 4 5 (132002775743440) true = box22706_15_gram180_right := by decide +kernel

def box22706_15_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram171_right.bind (run row22706Orientation.signs 19 0x80738571a94071947094b2838271a0513240a0959785a7549754a354a1544253405195419540))).map Grid.toRows)
def box22706_15_gram187_run0 : Option (Grid 12) := box22706_15_gram187_run0Rows.map Grid.ofRows
theorem box22706_15_gram187_run0_eq : (box22706_15_gram171_right.bind (run row22706Orientation.signs 19 0x80738571a94071947094b2838271a0513240a0959785a7549754a354a1544253405195419540)) = box22706_15_gram187_run0 := by decide +kernel

theorem box22706_15_gram187_run : box22706_15_gram171_right.bind (run row22706Orientation.signs 19 0x80738571a94071947094b2838271a0513240a0959785a7549754a354a1544253405195419540) = box22706_15_gram187_run0 :=
  box22706_15_gram187_run0_eq

def box22706_15_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram187_run0 0 0 0 5 (202631117513296) false).map Grid.toRows)
def box22706_15_gram187_left : Option (Grid 12) := box22706_15_gram187_leftRows.map Grid.ofRows
theorem box22706_15_gram187_left_eq : splitChild? row22706Orientation.signs box22706_15_gram187_run0 0 0 0 5 (202631117513296) false = box22706_15_gram187_left := by decide +kernel

def box22706_15_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram187_run0 0 0 0 5 (202631117513296) true).map Grid.toRows)
def box22706_15_gram187_right : Option (Grid 12) := box22706_15_gram187_rightRows.map Grid.ofRows
theorem box22706_15_gram187_right_eq : splitChild? row22706Orientation.signs box22706_15_gram187_run0 0 0 0 5 (202631117513296) true = box22706_15_gram187_right := by decide +kernel

def box22706_15_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram187_right.bind (run row22706Orientation.signs 32 0xb296b0646593b083b3a263526042b781b571b9a0b4a06490b1a7b296b0646593b083b3a26042b781b9a0b4a064906340b1a7b296b064b083b3a26042b781b9a0b4a0b1a7b296b064b083b173b3a2b9a0b4a0b296b064b083b3a2b9a0b4a06490b0a6b296b9a5b583b083b3a2b0a2b0426042b781b5718571b4a06490a640b1a7b296b9a5b1a57194b583b0836042b781b57185716490b3a7b1a7b1a5a79597857194b5836042b781857192a06490b7a8b3a7b1a7b4a5b1a5a895a79597857194b583a2534253b3a2604275326490a940a2403210b7a8a895a795a395a0959785b2839853a2534253954391439043b3a275328271a3514351a2514051325021505310))).map Grid.toRows)
def box22706_15_gram193_run0 : Option (Grid 12) := box22706_15_gram193_run0Rows.map Grid.ofRows
theorem box22706_15_gram193_run0_eq : (box22706_15_gram187_right.bind (run row22706Orientation.signs 32 0xb296b0646593b083b3a263526042b781b571b9a0b4a06490b1a7b296b0646593b083b3a26042b781b9a0b4a064906340b1a7b296b064b083b3a26042b781b9a0b4a0b1a7b296b064b083b173b3a2b9a0b4a0b296b064b083b3a2b9a0b4a06490b0a6b296b9a5b583b083b3a2b0a2b0426042b781b5718571b4a06490a640b1a7b296b9a5b1a57194b583b0836042b781b57185716490b3a7b1a7b1a5a79597857194b5836042b781857192a06490b7a8b3a7b1a7b4a5b1a5a895a79597857194b583a2534253b3a2604275326490a940a2403210b7a8a895a795a395a0959785b2839853a2534253954391439043b3a275328271a3514351a2514051325021505310)) = box22706_15_gram193_run0 := by decide +kernel

def box22706_15_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram193_run0.bind (run row22706Orientation.signs 32 0xb296b0646593b083b3a263526042b781b571b9a0b4a06490b1a7b296b0646593b083b3a26042b781b9a0b4a064906340b1a7b296b064b083b3a26042b781b9a0b4a0b1a7b296b064b083b173b3a2b9a0b4a0b296b064b083b3a2b9a0b4a06490b0a6b296b9a5b583b083b3a2b0a2b0426042b781b5718571b4a06490a640b1a7b296b9a5b1a57194b583b0836042b781b57185716490b3a7b1a7b1a5a79597857194b5836042b781857192a06490b7a8b3a7b1a7b4a5b1a5a895a79597857194b583))).map Grid.toRows)
def box22706_15_gram193_run32 : Option (Grid 12) := box22706_15_gram193_run32Rows.map Grid.ofRows
theorem box22706_15_gram193_run32_eq : (box22706_15_gram193_run0.bind (run row22706Orientation.signs 32 0xb296b0646593b083b3a263526042b781b571b9a0b4a06490b1a7b296b0646593b083b3a26042b781b9a0b4a064906340b1a7b296b064b083b3a26042b781b9a0b4a0b1a7b296b064b083b173b3a2b9a0b4a0b296b064b083b3a2b9a0b4a06490b0a6b296b9a5b583b083b3a2b0a2b0426042b781b5718571b4a06490a640b1a7b296b9a5b1a57194b583b0836042b781b57185716490b3a7b1a7b1a5a79597857194b5836042b781857192a06490b7a8b3a7b1a7b4a5b1a5a895a79597857194b583)) = box22706_15_gram193_run32 := by decide +kernel

def box22706_15_gram193_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram193_run32.bind (run row22706Orientation.signs 32 0xb296b0646593b083b3a263526042b781b571b9a0b4a06490b1a7b296b0646593b083b3a26042b781b9a0b4a064906340b1a7b296b064b083b3a26042b781b9a0b4a0b1a7b296b064b083b173b3a2b9a0b4a0b296b064b083b3a2b9a0b4a06490b0a6b296b9a5b583b083b3a2b0a2b0426042b781b5718571b4a06490a640b1a7b296))).map Grid.toRows)
def box22706_15_gram193_run64 : Option (Grid 12) := box22706_15_gram193_run64Rows.map Grid.ofRows
theorem box22706_15_gram193_run64_eq : (box22706_15_gram193_run32.bind (run row22706Orientation.signs 32 0xb296b0646593b083b3a263526042b781b571b9a0b4a06490b1a7b296b0646593b083b3a26042b781b9a0b4a064906340b1a7b296b064b083b3a26042b781b9a0b4a0b1a7b296b064b083b173b3a2b9a0b4a0b296b064b083b3a2b9a0b4a06490b0a6b296b9a5b583b083b3a2b0a2b0426042b781b5718571b4a06490a640b1a7b296)) = box22706_15_gram193_run64 := by decide +kernel

def box22706_15_gram193_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram193_run64.bind (run row22706Orientation.signs 32 0xb296b0646593b083b3a263526042b781b571b9a0b4a06490b1a7b296b0646593b083b3a26042b781b9a0b4a064906340b1a7b296b064b083b3a26042b781b9a0b4a0))).map Grid.toRows)
def box22706_15_gram193_run96 : Option (Grid 12) := box22706_15_gram193_run96Rows.map Grid.ofRows
theorem box22706_15_gram193_run96_eq : (box22706_15_gram193_run64.bind (run row22706Orientation.signs 32 0xb296b0646593b083b3a263526042b781b571b9a0b4a06490b1a7b296b0646593b083b3a26042b781b9a0b4a064906340b1a7b296b064b083b3a26042b781b9a0b4a0)) = box22706_15_gram193_run96 := by decide +kernel

def box22706_15_gram193_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram193_run96.bind (run row22706Orientation.signs 1 0xb296))).map Grid.toRows)
def box22706_15_gram193_run128 : Option (Grid 12) := box22706_15_gram193_run128Rows.map Grid.ofRows
theorem box22706_15_gram193_run128_eq : (box22706_15_gram193_run96.bind (run row22706Orientation.signs 1 0xb296)) = box22706_15_gram193_run128 := by decide +kernel

theorem box22706_15_gram193_run : box22706_15_gram187_right.bind (run row22706Orientation.signs 129 0xb296b0646593b083b3a263526042b781b571b9a0b4a06490b1a7b296b0646593b083b3a26042b781b9a0b4a064906340b1a7b296b064b083b3a26042b781b9a0b4a0b1a7b296b064b083b173b3a2b9a0b4a0b296b064b083b3a2b9a0b4a06490b0a6b296b9a5b583b083b3a2b0a2b0426042b781b5718571b4a06490a640b1a7b296b9a5b1a57194b583b0836042b781b57185716490b3a7b1a7b1a5a79597857194b5836042b781857192a06490b7a8b3a7b1a7b4a5b1a5a895a79597857194b583a2534253b3a2604275326490a940a2403210b7a8a895a795a395a0959785b2839853a2534253954391439043b3a275328271a3514351a2514051325021505310) = box22706_15_gram193_run128 :=
  run_from_eq row22706Orientation.signs 32 97 0xb296b0646593b083b3a263526042b781b571b9a0b4a06490b1a7b296b0646593b083b3a26042b781b9a0b4a064906340b1a7b296b064b083b3a26042b781b9a0b4a0b1a7b296b064b083b173b3a2b9a0b4a0b296b064b083b3a2b9a0b4a06490b0a6b296b9a5b583b083b3a2b0a2b0426042b781b5718571b4a06490a640b1a7b296b9a5b1a57194b583b0836042b781b57185716490b3a7b1a7b1a5a79597857194b5836042b781857192a06490b7a8b3a7b1a7b4a5b1a5a895a79597857194b583a2534253b3a2604275326490a940a2403210b7a8a895a795a395a0959785b2839853a2534253954391439043b3a275328271a3514351a2514051325021505310 box22706_15_gram193_run0_eq (run_from_eq row22706Orientation.signs 32 65 0xb296b0646593b083b3a263526042b781b571b9a0b4a06490b1a7b296b0646593b083b3a26042b781b9a0b4a064906340b1a7b296b064b083b3a26042b781b9a0b4a0b1a7b296b064b083b173b3a2b9a0b4a0b296b064b083b3a2b9a0b4a06490b0a6b296b9a5b583b083b3a2b0a2b0426042b781b5718571b4a06490a640b1a7b296b9a5b1a57194b583b0836042b781b57185716490b3a7b1a7b1a5a79597857194b5836042b781857192a06490b7a8b3a7b1a7b4a5b1a5a895a79597857194b583 box22706_15_gram193_run32_eq (run_from_eq row22706Orientation.signs 32 33 0xb296b0646593b083b3a263526042b781b571b9a0b4a06490b1a7b296b0646593b083b3a26042b781b9a0b4a064906340b1a7b296b064b083b3a26042b781b9a0b4a0b1a7b296b064b083b173b3a2b9a0b4a0b296b064b083b3a2b9a0b4a06490b0a6b296b9a5b583b083b3a2b0a2b0426042b781b5718571b4a06490a640b1a7b296 box22706_15_gram193_run64_eq (run_from_eq row22706Orientation.signs 32 1 0xb296b0646593b083b3a263526042b781b571b9a0b4a06490b1a7b296b0646593b083b3a26042b781b9a0b4a064906340b1a7b296b064b083b3a26042b781b9a0b4a0 box22706_15_gram193_run96_eq (box22706_15_gram193_run128_eq))))

def box22706_15_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram193_run128 0 0 4 5 (140603045416948) false).map Grid.toRows)
def box22706_15_gram193_left : Option (Grid 12) := box22706_15_gram193_leftRows.map Grid.ofRows
theorem box22706_15_gram193_left_eq : splitChild? row22706Orientation.signs box22706_15_gram193_run128 0 0 4 5 (140603045416948) false = box22706_15_gram193_left := by decide +kernel

def box22706_15_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram193_run128 0 0 4 5 (140603045416948) true).map Grid.toRows)
def box22706_15_gram193_right : Option (Grid 12) := box22706_15_gram193_rightRows.map Grid.ofRows
theorem box22706_15_gram193_right_eq : splitChild? row22706Orientation.signs box22706_15_gram193_run128 0 0 4 5 (140603045416948) true = box22706_15_gram193_right := by decide +kernel

def box22706_15_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram100_right.bind (run row22706Orientation.signs 32 0x548797857194957497548073425391437532857153714351405195415031439032408430548797857194709495749754807342539143753285715371435140519541439032408430548797857194709495749754807342539143753285715371435140519541439032408430548797857194709495749754807342539143753285715371435140519541439032408430548797857194709495749754807342539143753285715371435140519541439032408430548797857194709495749754425391437532435140519541439032408430548797859574425391434351405195414390843054879785847595744051954143908430548797859574805140519541439084305487978595748073753240519541439084305487405184305487978540519541a341439095408430))).map Grid.toRows)
def box22706_15_gram198_run0 : Option (Grid 12) := box22706_15_gram198_run0Rows.map Grid.ofRows
theorem box22706_15_gram198_run0_eq : (box22706_15_gram100_right.bind (run row22706Orientation.signs 32 0x548797857194957497548073425391437532857153714351405195415031439032408430548797857194709495749754807342539143753285715371435140519541439032408430548797857194709495749754807342539143753285715371435140519541439032408430548797857194709495749754807342539143753285715371435140519541439032408430548797857194709495749754807342539143753285715371435140519541439032408430548797857194709495749754425391437532435140519541439032408430548797859574425391434351405195414390843054879785847595744051954143908430548797859574805140519541439084305487978595748073753240519541439084305487405184305487978540519541a341439095408430)) = box22706_15_gram198_run0 := by decide +kernel

def box22706_15_gram198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram198_run0.bind (run row22706Orientation.signs 32 0x54879785719495749754807342539143753285715371435140519541503143903240843054879785719470949574975480734253914375328571537143514051954143903240843054879785719470949574975480734253914375328571537143514051954143903240843054879785719470949574975480734253914375328571537143514051954143903240843054879785719470949574975480734253914375328571537143514051954143903240843054879785719470949574975442539143753243514051954143903240843054879785957442539143435140519541439084305487978584759574))).map Grid.toRows)
def box22706_15_gram198_run32 : Option (Grid 12) := box22706_15_gram198_run32Rows.map Grid.ofRows
theorem box22706_15_gram198_run32_eq : (box22706_15_gram198_run0.bind (run row22706Orientation.signs 32 0x54879785719495749754807342539143753285715371435140519541503143903240843054879785719470949574975480734253914375328571537143514051954143903240843054879785719470949574975480734253914375328571537143514051954143903240843054879785719470949574975480734253914375328571537143514051954143903240843054879785719470949574975480734253914375328571537143514051954143903240843054879785719470949574975442539143753243514051954143903240843054879785957442539143435140519541439084305487978584759574)) = box22706_15_gram198_run32 := by decide +kernel

def box22706_15_gram198_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram198_run32.bind (run row22706Orientation.signs 32 0x548797857194957497548073425391437532857153714351405195415031439032408430548797857194709495749754807342539143753285715371435140519541439032408430548797857194709495749754807342539143753285715371435140519541439032408430548797857194709495749754807342539143753285715371435140519541439032408430548797857194709495749754807342539143753285715371435140519541))).map Grid.toRows)
def box22706_15_gram198_run64 : Option (Grid 12) := box22706_15_gram198_run64Rows.map Grid.ofRows
theorem box22706_15_gram198_run64_eq : (box22706_15_gram198_run32.bind (run row22706Orientation.signs 32 0x548797857194957497548073425391437532857153714351405195415031439032408430548797857194709495749754807342539143753285715371435140519541439032408430548797857194709495749754807342539143753285715371435140519541439032408430548797857194709495749754807342539143753285715371435140519541439032408430548797857194709495749754807342539143753285715371435140519541)) = box22706_15_gram198_run64 := by decide +kernel

def box22706_15_gram198_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram198_run64.bind (run row22706Orientation.signs 32 0x5487978571949574975480734253914375328571537143514051954150314390324084305487978571947094957497548073425391437532857153714351405195414390324084305487978571947094957497548073425391437532857153714351405195414390324084305487))).map Grid.toRows)
def box22706_15_gram198_run96 : Option (Grid 12) := box22706_15_gram198_run96Rows.map Grid.ofRows
theorem box22706_15_gram198_run96_eq : (box22706_15_gram198_run64.bind (run row22706Orientation.signs 32 0x5487978571949574975480734253914375328571537143514051954150314390324084305487978571947094957497548073425391437532857153714351405195414390324084305487978571947094957497548073425391437532857153714351405195414390324084305487)) = box22706_15_gram198_run96 := by decide +kernel

def box22706_15_gram198_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram198_run96.bind (run row22706Orientation.signs 23 0x54879785719495749754807342539143753285715371435140519541503143903240843054879785719470949574))).map Grid.toRows)
def box22706_15_gram198_run128 : Option (Grid 12) := box22706_15_gram198_run128Rows.map Grid.ofRows
theorem box22706_15_gram198_run128_eq : (box22706_15_gram198_run96.bind (run row22706Orientation.signs 23 0x54879785719495749754807342539143753285715371435140519541503143903240843054879785719470949574)) = box22706_15_gram198_run128 := by decide +kernel

theorem box22706_15_gram198_run : box22706_15_gram100_right.bind (run row22706Orientation.signs 151 0x548797857194957497548073425391437532857153714351405195415031439032408430548797857194709495749754807342539143753285715371435140519541439032408430548797857194709495749754807342539143753285715371435140519541439032408430548797857194709495749754807342539143753285715371435140519541439032408430548797857194709495749754807342539143753285715371435140519541439032408430548797857194709495749754425391437532435140519541439032408430548797859574425391434351405195414390843054879785847595744051954143908430548797859574805140519541439084305487978595748073753240519541439084305487405184305487978540519541a341439095408430) = box22706_15_gram198_run128 :=
  run_from_eq row22706Orientation.signs 32 119 0x548797857194957497548073425391437532857153714351405195415031439032408430548797857194709495749754807342539143753285715371435140519541439032408430548797857194709495749754807342539143753285715371435140519541439032408430548797857194709495749754807342539143753285715371435140519541439032408430548797857194709495749754807342539143753285715371435140519541439032408430548797857194709495749754425391437532435140519541439032408430548797859574425391434351405195414390843054879785847595744051954143908430548797859574805140519541439084305487978595748073753240519541439084305487405184305487978540519541a341439095408430 box22706_15_gram198_run0_eq (run_from_eq row22706Orientation.signs 32 87 0x54879785719495749754807342539143753285715371435140519541503143903240843054879785719470949574975480734253914375328571537143514051954143903240843054879785719470949574975480734253914375328571537143514051954143903240843054879785719470949574975480734253914375328571537143514051954143903240843054879785719470949574975480734253914375328571537143514051954143903240843054879785719470949574975442539143753243514051954143903240843054879785957442539143435140519541439084305487978584759574 box22706_15_gram198_run32_eq (run_from_eq row22706Orientation.signs 32 55 0x548797857194957497548073425391437532857153714351405195415031439032408430548797857194709495749754807342539143753285715371435140519541439032408430548797857194709495749754807342539143753285715371435140519541439032408430548797857194709495749754807342539143753285715371435140519541439032408430548797857194709495749754807342539143753285715371435140519541 box22706_15_gram198_run64_eq (run_from_eq row22706Orientation.signs 32 23 0x5487978571949574975480734253914375328571537143514051954150314390324084305487978571947094957497548073425391437532857153714351405195414390324084305487978571947094957497548073425391437532857153714351405195414390324084305487 box22706_15_gram198_run96_eq (box22706_15_gram198_run128_eq))))

def box22706_15_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram198_run128 0 0 0 5 (185522198330136) false).map Grid.toRows)
def box22706_15_gram198_left : Option (Grid 12) := box22706_15_gram198_leftRows.map Grid.ofRows
theorem box22706_15_gram198_left_eq : splitChild? row22706Orientation.signs box22706_15_gram198_run128 0 0 0 5 (185522198330136) false = box22706_15_gram198_left := by decide +kernel

def box22706_15_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram198_run128 0 0 0 5 (185522198330136) true).map Grid.toRows)
def box22706_15_gram198_right : Option (Grid 12) := box22706_15_gram198_rightRows.map Grid.ofRows
theorem box22706_15_gram198_right_eq : splitChild? row22706Orientation.signs box22706_15_gram198_run128 0 0 0 5 (185522198330136) true = box22706_15_gram198_right := by decide +kernel

theorem box22706_15_gram202_run : box22706_15_gram198_right.bind (run row22706Orientation.signs 0 0x0) = box22706_15_gram198_right :=
  run_from_zero row22706Orientation.signs 0 box22706_15_gram198_right

def box22706_15_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram198_right 0 0 4 5 (160097655717503) false).map Grid.toRows)
def box22706_15_gram202_left : Option (Grid 12) := box22706_15_gram202_leftRows.map Grid.ofRows
theorem box22706_15_gram202_left_eq : splitChild? row22706Orientation.signs box22706_15_gram198_right 0 0 4 5 (160097655717503) false = box22706_15_gram202_left := by decide +kernel

def box22706_15_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram198_right 0 0 4 5 (160097655717503) true).map Grid.toRows)
def box22706_15_gram202_right : Option (Grid 12) := box22706_15_gram202_rightRows.map Grid.ofRows
theorem box22706_15_gram202_right_eq : splitChild? row22706Orientation.signs box22706_15_gram198_right 0 0 4 5 (160097655717503) true = box22706_15_gram202_right := by decide +kernel

def box22706_15_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram202_left.bind (run row22706Orientation.signs 5 0x71a4a7549754a1549541))).map Grid.toRows)
def box22706_15_gram203_run0 : Option (Grid 12) := box22706_15_gram203_run0Rows.map Grid.ofRows
theorem box22706_15_gram203_run0_eq : (box22706_15_gram202_left.bind (run row22706Orientation.signs 5 0x71a4a7549754a1549541)) = box22706_15_gram203_run0 := by decide +kernel

theorem box22706_15_gram203_run : box22706_15_gram202_left.bind (run row22706Orientation.signs 5 0x71a4a7549754a1549541) = box22706_15_gram203_run0 :=
  box22706_15_gram203_run0_eq

def box22706_15_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram203_run0 0 0 0 5 (197610527989787) false).map Grid.toRows)
def box22706_15_gram203_left : Option (Grid 12) := box22706_15_gram203_leftRows.map Grid.ofRows
theorem box22706_15_gram203_left_eq : splitChild? row22706Orientation.signs box22706_15_gram203_run0 0 0 0 5 (197610527989787) false = box22706_15_gram203_left := by decide +kernel

def box22706_15_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram203_run0 0 0 0 5 (197610527989787) true).map Grid.toRows)
def box22706_15_gram203_right : Option (Grid 12) := box22706_15_gram203_rightRows.map Grid.ofRows
theorem box22706_15_gram203_right_eq : splitChild? row22706Orientation.signs box22706_15_gram203_run0 0 0 0 5 (197610527989787) true = box22706_15_gram203_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
