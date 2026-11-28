module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21997 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21997_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21997Pattern row21997Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box21997_11_start : Option (Grid 12) := box21997_11_startRows.map Grid.ofRows
theorem box21997_11_start_eq : (some (angleStart row21997Pattern row21997Cuts (209329421742506, 209698857649439))) = box21997_11_start := by decide +kernel

def box21997_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_start.bind (run row21997Orientation.signs 19 0x2153b1323210b253215321303210215321303210b2959283215321303210218595b3b0939583))).map Grid.toRows)
def box21997_11_gram0_run0 : Option (Grid 12) := box21997_11_gram0_run0Rows.map Grid.ofRows
theorem box21997_11_gram0_run0_eq : (box21997_11_start.bind (run row21997Orientation.signs 19 0x2153b1323210b253215321303210215321303210b2959283215321303210218595b3b0939583)) = box21997_11_gram0_run0 := by decide +kernel

theorem box21997_11_gram0_run : box21997_11_start.bind (run row21997Orientation.signs 19 0x2153b1323210b253215321303210215321303210b2959283215321303210218595b3b0939583) = box21997_11_gram0_run0 :=
  box21997_11_gram0_run0_eq

def box21997_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_11_gram0_run0 0 0 1 11 (104644277893714) false).map Grid.toRows)
def box21997_11_gram0_left : Option (Grid 12) := box21997_11_gram0_leftRows.map Grid.ofRows
theorem box21997_11_gram0_left_eq : splitChild? row21997Orientation.signs box21997_11_gram0_run0 0 0 1 11 (104644277893714) false = box21997_11_gram0_left := by decide +kernel

def box21997_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_11_gram0_run0 0 0 1 11 (104644277893714) true).map Grid.toRows)
def box21997_11_gram0_right : Option (Grid 12) := box21997_11_gram0_rightRows.map Grid.ofRows
theorem box21997_11_gram0_right_eq : splitChild? row21997Orientation.signs box21997_11_gram0_run0 0 0 1 11 (104644277893714) true = box21997_11_gram0_right := by decide +kernel

def box21997_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram0_right.bind (run row21997Orientation.signs 3 0x8091712091b5))).map Grid.toRows)
def box21997_11_gram2_run0 : Option (Grid 12) := box21997_11_gram2_run0Rows.map Grid.ofRows
theorem box21997_11_gram2_run0_eq : (box21997_11_gram0_right.bind (run row21997Orientation.signs 3 0x8091712091b5)) = box21997_11_gram2_run0 := by decide +kernel

theorem box21997_11_gram2_run : box21997_11_gram0_right.bind (run row21997Orientation.signs 3 0x8091712091b5) = box21997_11_gram2_run0 :=
  box21997_11_gram2_run0_eq

def box21997_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_11_gram2_run0 0 0 1 11 (131295611156380) false).map Grid.toRows)
def box21997_11_gram2_left : Option (Grid 12) := box21997_11_gram2_leftRows.map Grid.ofRows
theorem box21997_11_gram2_left_eq : splitChild? row21997Orientation.signs box21997_11_gram2_run0 0 0 1 11 (131295611156380) false = box21997_11_gram2_left := by decide +kernel

def box21997_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_11_gram2_run0 0 0 1 11 (131295611156380) true).map Grid.toRows)
def box21997_11_gram2_right : Option (Grid 12) := box21997_11_gram2_rightRows.map Grid.ofRows
theorem box21997_11_gram2_right_eq : splitChild? row21997Orientation.signs box21997_11_gram2_run0 0 0 1 11 (131295611156380) true = box21997_11_gram2_right := by decide +kernel

def box21997_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram2_left.bind (run row21997Orientation.signs 5 0x21b5b2532130321021b5))).map Grid.toRows)
def box21997_11_gram3_run0 : Option (Grid 12) := box21997_11_gram3_run0Rows.map Grid.ofRows
theorem box21997_11_gram3_run0_eq : (box21997_11_gram2_left.bind (run row21997Orientation.signs 5 0x21b5b2532130321021b5)) = box21997_11_gram3_run0 := by decide +kernel

theorem box21997_11_gram3_run : box21997_11_gram2_left.bind (run row21997Orientation.signs 5 0x21b5b2532130321021b5) = box21997_11_gram3_run0 :=
  box21997_11_gram3_run0_eq

def box21997_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_11_gram3_run0 0 0 1 11 (117969944525047) false).map Grid.toRows)
def box21997_11_gram3_left : Option (Grid 12) := box21997_11_gram3_leftRows.map Grid.ofRows
theorem box21997_11_gram3_left_eq : splitChild? row21997Orientation.signs box21997_11_gram3_run0 0 0 1 11 (117969944525047) false = box21997_11_gram3_left := by decide +kernel

def box21997_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_11_gram3_run0 0 0 1 11 (117969944525047) true).map Grid.toRows)
def box21997_11_gram3_right : Option (Grid 12) := box21997_11_gram3_rightRows.map Grid.ofRows
theorem box21997_11_gram3_right_eq : splitChild? row21997Orientation.signs box21997_11_gram3_run0 0 0 1 11 (117969944525047) true = box21997_11_gram3_right := by decide +kernel

def box21997_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram3_right.bind (run row21997Orientation.signs 6 0xb490908380b3b05150213210))).map Grid.toRows)
def box21997_11_gram5_run0 : Option (Grid 12) := box21997_11_gram5_run0Rows.map Grid.ofRows
theorem box21997_11_gram5_run0_eq : (box21997_11_gram3_right.bind (run row21997Orientation.signs 6 0xb490908380b3b05150213210)) = box21997_11_gram5_run0 := by decide +kernel

theorem box21997_11_gram5_run : box21997_11_gram3_right.bind (run row21997Orientation.signs 6 0xb490908380b3b05150213210) = box21997_11_gram5_run0 :=
  box21997_11_gram5_run0_eq

def box21997_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_11_gram5_run0 0 0 1 11 (124632777840713) false).map Grid.toRows)
def box21997_11_gram5_left : Option (Grid 12) := box21997_11_gram5_leftRows.map Grid.ofRows
theorem box21997_11_gram5_left_eq : splitChild? row21997Orientation.signs box21997_11_gram5_run0 0 0 1 11 (124632777840713) false = box21997_11_gram5_left := by decide +kernel

def box21997_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_11_gram5_run0 0 0 1 11 (124632777840713) true).map Grid.toRows)
def box21997_11_gram5_right : Option (Grid 12) := box21997_11_gram5_rightRows.map Grid.ofRows
theorem box21997_11_gram5_right_eq : splitChild? row21997Orientation.signs box21997_11_gram5_run0 0 0 1 11 (124632777840713) true = box21997_11_gram5_right := by decide +kernel

def box21997_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram5_left.bind (run row21997Orientation.signs 7 0x71902130321021b570917185b051))).map Grid.toRows)
def box21997_11_gram6_run0 : Option (Grid 12) := box21997_11_gram6_run0Rows.map Grid.ofRows
theorem box21997_11_gram6_run0_eq : (box21997_11_gram5_left.bind (run row21997Orientation.signs 7 0x71902130321021b570917185b051)) = box21997_11_gram6_run0 := by decide +kernel

theorem box21997_11_gram6_run : box21997_11_gram5_left.bind (run row21997Orientation.signs 7 0x71902130321021b570917185b051) = box21997_11_gram6_run0 :=
  box21997_11_gram6_run0_eq

def box21997_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_11_gram6_run0 0 0 1 11 (121301361182880) false).map Grid.toRows)
def box21997_11_gram6_left : Option (Grid 12) := box21997_11_gram6_leftRows.map Grid.ofRows
theorem box21997_11_gram6_left_eq : splitChild? row21997Orientation.signs box21997_11_gram6_run0 0 0 1 11 (121301361182880) false = box21997_11_gram6_left := by decide +kernel

def box21997_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_11_gram6_run0 0 0 1 11 (121301361182880) true).map Grid.toRows)
def box21997_11_gram6_right : Option (Grid 12) := box21997_11_gram6_rightRows.map Grid.ofRows
theorem box21997_11_gram6_right_eq : splitChild? row21997Orientation.signs box21997_11_gram6_run0 0 0 1 11 (121301361182880) true = box21997_11_gram6_right := by decide +kernel

def box21997_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram6_right.bind (run row21997Orientation.signs 15 0xa197a0917190a097908370918410a197718585b391b381b380b3b051b031))).map Grid.toRows)
def box21997_11_gram8_run0 : Option (Grid 12) := box21997_11_gram8_run0Rows.map Grid.ofRows
theorem box21997_11_gram8_run0_eq : (box21997_11_gram6_right.bind (run row21997Orientation.signs 15 0xa197a0917190a097908370918410a197718585b391b381b380b3b051b031)) = box21997_11_gram8_run0 := by decide +kernel

theorem box21997_11_gram8_run : box21997_11_gram6_right.bind (run row21997Orientation.signs 15 0xa197a0917190a097908370918410a197718585b391b381b380b3b051b031) = box21997_11_gram8_run0 :=
  box21997_11_gram8_run0_eq

def box21997_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_11_gram8_run0 0 0 1 11 (122967069511796) false).map Grid.toRows)
def box21997_11_gram8_left : Option (Grid 12) := box21997_11_gram8_leftRows.map Grid.ofRows
theorem box21997_11_gram8_left_eq : splitChild? row21997Orientation.signs box21997_11_gram8_run0 0 0 1 11 (122967069511796) false = box21997_11_gram8_left := by decide +kernel

def box21997_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_11_gram8_run0 0 0 1 11 (122967069511796) true).map Grid.toRows)
def box21997_11_gram8_right : Option (Grid 12) := box21997_11_gram8_rightRows.map Grid.ofRows
theorem box21997_11_gram8_right_eq : splitChild? row21997Orientation.signs box21997_11_gram8_run0 0 0 1 11 (122967069511796) true = box21997_11_gram8_right := by decide +kernel

def box21997_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram8_right.bind (run row21997Orientation.signs 32 0x60b24091b690946060b2b69060b2b69060b2b690b25360b23210a09782b3b253b7819781b6907190213032102130321060b2b69021303210b7839083b25360b2b6902130321021b57385718595b385b391b381b380b3b253a3b153b1a0b150b1b051b031))).map Grid.toRows)
def box21997_11_gram12_run0 : Option (Grid 12) := box21997_11_gram12_run0Rows.map Grid.ofRows
theorem box21997_11_gram12_run0_eq : (box21997_11_gram8_right.bind (run row21997Orientation.signs 32 0x60b24091b690946060b2b69060b2b69060b2b690b25360b23210a09782b3b253b7819781b6907190213032102130321060b2b69021303210b7839083b25360b2b6902130321021b57385718595b385b391b381b380b3b253a3b153b1a0b150b1b051b031)) = box21997_11_gram12_run0 := by decide +kernel

def box21997_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram12_run0.bind (run row21997Orientation.signs 18 0x60b24091b690946060b2b69060b2b69060b2b690b25360b23210a09782b3b253b7819781))).map Grid.toRows)
def box21997_11_gram12_run32 : Option (Grid 12) := box21997_11_gram12_run32Rows.map Grid.ofRows
theorem box21997_11_gram12_run32_eq : (box21997_11_gram12_run0.bind (run row21997Orientation.signs 18 0x60b24091b690946060b2b69060b2b69060b2b690b25360b23210a09782b3b253b7819781)) = box21997_11_gram12_run32 := by decide +kernel

theorem box21997_11_gram12_run : box21997_11_gram8_right.bind (run row21997Orientation.signs 50 0x60b24091b690946060b2b69060b2b69060b2b690b25360b23210a09782b3b253b7819781b6907190213032102130321060b2b69021303210b7839083b25360b2b6902130321021b57385718595b385b391b381b380b3b253a3b153b1a0b150b1b051b031) = box21997_11_gram12_run32 :=
  run_from_eq row21997Orientation.signs 32 18 0x60b24091b690946060b2b69060b2b69060b2b690b25360b23210a09782b3b253b7819781b6907190213032102130321060b2b69021303210b7839083b25360b2b6902130321021b57385718595b385b391b381b380b3b253a3b153b1a0b150b1b051b031 box21997_11_gram12_run0_eq (box21997_11_gram12_run32_eq)

def box21997_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_11_gram12_run32 0 0 6 7 (131276023233285) false).map Grid.toRows)
def box21997_11_gram12_left : Option (Grid 12) := box21997_11_gram12_leftRows.map Grid.ofRows
theorem box21997_11_gram12_left_eq : splitChild? row21997Orientation.signs box21997_11_gram12_run32 0 0 6 7 (131276023233285) false = box21997_11_gram12_left := by decide +kernel

def box21997_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_11_gram12_run32 0 0 6 7 (131276023233285) true).map Grid.toRows)
def box21997_11_gram12_right : Option (Grid 12) := box21997_11_gram12_rightRows.map Grid.ofRows
theorem box21997_11_gram12_right_eq : splitChild? row21997Orientation.signs box21997_11_gram12_run32 0 0 6 7 (131276023233285) true = box21997_11_gram12_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
