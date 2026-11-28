module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19941 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19941_18_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19941Pattern row19941Cuts (207112806300908, 207297524254374)))).map Grid.toRows)
def box19941_18_start : Option (Grid 12) := box19941_18_startRows.map Grid.ofRows
theorem box19941_18_start_eq : (some (angleStart row19941Pattern row19941Cuts (207112806300908, 207297524254374))) = box19941_18_start := by decide +kernel

def box19941_18_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_start.bind (run row19941Orientation.signs 14 0x2130321021533210215321303210215332102153b652753121303210))).map Grid.toRows)
def box19941_18_gram0_run0 : Option (Grid 12) := box19941_18_gram0_run0Rows.map Grid.ofRows
theorem box19941_18_gram0_run0_eq : (box19941_18_start.bind (run row19941Orientation.signs 14 0x2130321021533210215321303210215332102153b652753121303210)) = box19941_18_gram0_run0 := by decide +kernel

theorem box19941_18_gram0_run : box19941_18_start.bind (run row19941Orientation.signs 14 0x2130321021533210215321303210215332102153b652753121303210) = box19941_18_gram0_run0 :=
  box19941_18_gram0_run0_eq

def box19941_18_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram0_run0 0 0 1 11 (115307465558144) false).map Grid.toRows)
def box19941_18_gram0_left : Option (Grid 12) := box19941_18_gram0_leftRows.map Grid.ofRows
theorem box19941_18_gram0_left_eq : splitChild? row19941Orientation.signs box19941_18_gram0_run0 0 0 1 11 (115307465558144) false = box19941_18_gram0_left := by decide +kernel

def box19941_18_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram0_run0 0 0 1 11 (115307465558144) true).map Grid.toRows)
def box19941_18_gram0_right : Option (Grid 12) := box19941_18_gram0_rightRows.map Grid.ofRows
theorem box19941_18_gram0_right_eq : splitChild? row19941Orientation.signs box19941_18_gram0_run0 0 0 1 11 (115307465558144) true = box19941_18_gram0_right := by decide +kernel

def box19941_18_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram0_left.bind (run row19941Orientation.signs 25 0x6120615360328230632042103210725360525021213032102153213032102153213032102153753221303210215321303210))).map Grid.toRows)
def box19941_18_gram1_run0 : Option (Grid 12) := box19941_18_gram1_run0Rows.map Grid.ofRows
theorem box19941_18_gram1_run0_eq : (box19941_18_gram0_left.bind (run row19941Orientation.signs 25 0x6120615360328230632042103210725360525021213032102153213032102153213032102153753221303210215321303210)) = box19941_18_gram1_run0 := by decide +kernel

theorem box19941_18_gram1_run : box19941_18_gram0_left.bind (run row19941Orientation.signs 25 0x6120615360328230632042103210725360525021213032102153213032102153213032102153753221303210215321303210) = box19941_18_gram1_run0 :=
  box19941_18_gram1_run0_eq

def box19941_18_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram1_run0 0 0 3 11 (-115307465558144) false).map Grid.toRows)
def box19941_18_gram1_left : Option (Grid 12) := box19941_18_gram1_leftRows.map Grid.ofRows
theorem box19941_18_gram1_left_eq : splitChild? row19941Orientation.signs box19941_18_gram1_run0 0 0 3 11 (-115307465558144) false = box19941_18_gram1_left := by decide +kernel

def box19941_18_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram1_run0 0 0 3 11 (-115307465558144) true).map Grid.toRows)
def box19941_18_gram1_right : Option (Grid 12) := box19941_18_gram1_rightRows.map Grid.ofRows
theorem box19941_18_gram1_right_eq : splitChild? row19941Orientation.signs box19941_18_gram1_run0 0 0 3 11 (-115307465558144) true = box19941_18_gram1_right := by decide +kernel

def box19941_18_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram1_left.bind (run row19941Orientation.signs 1 0x93b8))).map Grid.toRows)
def box19941_18_gram2_run0 : Option (Grid 12) := box19941_18_gram2_run0Rows.map Grid.ofRows
theorem box19941_18_gram2_run0_eq : (box19941_18_gram1_left.bind (run row19941Orientation.signs 1 0x93b8)) = box19941_18_gram2_run0 := by decide +kernel

theorem box19941_18_gram2_run : box19941_18_gram1_left.bind (run row19941Orientation.signs 1 0x93b8) = box19941_18_gram2_run0 :=
  box19941_18_gram2_run0_eq

def box19941_18_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram2_run0 0 0 4 11 (115307465558144) false).map Grid.toRows)
def box19941_18_gram2_left : Option (Grid 12) := box19941_18_gram2_leftRows.map Grid.ofRows
theorem box19941_18_gram2_left_eq : splitChild? row19941Orientation.signs box19941_18_gram2_run0 0 0 4 11 (115307465558144) false = box19941_18_gram2_left := by decide +kernel

def box19941_18_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram2_run0 0 0 4 11 (115307465558144) true).map Grid.toRows)
def box19941_18_gram2_right : Option (Grid 12) := box19941_18_gram2_rightRows.map Grid.ofRows
theorem box19941_18_gram2_right_eq : splitChild? row19941Orientation.signs box19941_18_gram2_run0 0 0 4 11 (115307465558144) true = box19941_18_gram2_right := by decide +kernel

theorem box19941_18_gram3_run : box19941_18_gram2_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram2_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram2_left

def box19941_18_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram2_left 0 0 1 11 (69312436210029) false).map Grid.toRows)
def box19941_18_gram3_left : Option (Grid 12) := box19941_18_gram3_leftRows.map Grid.ofRows
theorem box19941_18_gram3_left_eq : splitChild? row19941Orientation.signs box19941_18_gram2_left 0 0 1 11 (69312436210029) false = box19941_18_gram3_left := by decide +kernel

def box19941_18_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram2_left 0 0 1 11 (69312436210029) true).map Grid.toRows)
def box19941_18_gram3_right : Option (Grid 12) := box19941_18_gram3_rightRows.map Grid.ofRows
theorem box19941_18_gram3_right_eq : splitChild? row19941Orientation.signs box19941_18_gram2_left 0 0 1 11 (69312436210029) true = box19941_18_gram3_right := by decide +kernel

theorem box19941_18_gram4_run : box19941_18_gram3_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram3_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram3_left

def box19941_18_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram3_left 0 0 3 11 (-161302494906259) false).map Grid.toRows)
def box19941_18_gram4_left : Option (Grid 12) := box19941_18_gram4_leftRows.map Grid.ofRows
theorem box19941_18_gram4_left_eq : splitChild? row19941Orientation.signs box19941_18_gram3_left 0 0 3 11 (-161302494906259) false = box19941_18_gram4_left := by decide +kernel

def box19941_18_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram3_left 0 0 3 11 (-161302494906259) true).map Grid.toRows)
def box19941_18_gram4_right : Option (Grid 12) := box19941_18_gram4_rightRows.map Grid.ofRows
theorem box19941_18_gram4_right_eq : splitChild? row19941Orientation.signs box19941_18_gram3_left 0 0 3 11 (-161302494906259) true = box19941_18_gram4_right := by decide +kernel

theorem box19941_18_gram10_run : box19941_18_gram4_right.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram4_right :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram4_right

def box19941_18_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram4_right 0 0 4 11 (69312436210029) false).map Grid.toRows)
def box19941_18_gram10_left : Option (Grid 12) := box19941_18_gram10_leftRows.map Grid.ofRows
theorem box19941_18_gram10_left_eq : splitChild? row19941Orientation.signs box19941_18_gram4_right 0 0 4 11 (69312436210029) false = box19941_18_gram10_left := by decide +kernel

def box19941_18_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram4_right 0 0 4 11 (69312436210029) true).map Grid.toRows)
def box19941_18_gram10_right : Option (Grid 12) := box19941_18_gram10_rightRows.map Grid.ofRows
theorem box19941_18_gram10_right_eq : splitChild? row19941Orientation.signs box19941_18_gram4_right 0 0 4 11 (69312436210029) true = box19941_18_gram10_right := by decide +kernel

theorem box19941_18_gram11_run : box19941_18_gram10_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram10_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram10_left

def box19941_18_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram10_left 0 0 1 11 (46314921535971) false).map Grid.toRows)
def box19941_18_gram11_left : Option (Grid 12) := box19941_18_gram11_leftRows.map Grid.ofRows
theorem box19941_18_gram11_left_eq : splitChild? row19941Orientation.signs box19941_18_gram10_left 0 0 1 11 (46314921535971) false = box19941_18_gram11_left := by decide +kernel

def box19941_18_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram10_left 0 0 1 11 (46314921535971) true).map Grid.toRows)
def box19941_18_gram11_right : Option (Grid 12) := box19941_18_gram11_rightRows.map Grid.ofRows
theorem box19941_18_gram11_right_eq : splitChild? row19941Orientation.signs box19941_18_gram10_left 0 0 1 11 (46314921535971) true = box19941_18_gram11_right := by decide +kernel

def box19941_18_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram11_left.bind (run row19941Orientation.signs 3 0xb652b052b251))).map Grid.toRows)
def box19941_18_gram12_run0 : Option (Grid 12) := box19941_18_gram12_run0Rows.map Grid.ofRows
theorem box19941_18_gram12_run0_eq : (box19941_18_gram11_left.bind (run row19941Orientation.signs 3 0xb652b052b251)) = box19941_18_gram12_run0 := by decide +kernel

theorem box19941_18_gram12_run : box19941_18_gram11_left.bind (run row19941Orientation.signs 3 0xb652b052b251) = box19941_18_gram12_run0 :=
  box19941_18_gram12_run0_eq

def box19941_18_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram12_run0 0 0 3 11 (-138304980232202) false).map Grid.toRows)
def box19941_18_gram12_left : Option (Grid 12) := box19941_18_gram12_leftRows.map Grid.ofRows
theorem box19941_18_gram12_left_eq : splitChild? row19941Orientation.signs box19941_18_gram12_run0 0 0 3 11 (-138304980232202) false = box19941_18_gram12_left := by decide +kernel

def box19941_18_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram12_run0 0 0 3 11 (-138304980232202) true).map Grid.toRows)
def box19941_18_gram12_right : Option (Grid 12) := box19941_18_gram12_rightRows.map Grid.ofRows
theorem box19941_18_gram12_right_eq : splitChild? row19941Orientation.signs box19941_18_gram12_run0 0 0 3 11 (-138304980232202) true = box19941_18_gram12_right := by decide +kernel

theorem box19941_18_gram51_run : box19941_18_gram11_right.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram11_right :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram11_right

def box19941_18_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram11_right 0 0 3 11 (-138304980232202) false).map Grid.toRows)
def box19941_18_gram51_left : Option (Grid 12) := box19941_18_gram51_leftRows.map Grid.ofRows
theorem box19941_18_gram51_left_eq : splitChild? row19941Orientation.signs box19941_18_gram11_right 0 0 3 11 (-138304980232202) false = box19941_18_gram51_left := by decide +kernel

def box19941_18_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram11_right 0 0 3 11 (-138304980232202) true).map Grid.toRows)
def box19941_18_gram51_right : Option (Grid 12) := box19941_18_gram51_rightRows.map Grid.ofRows
theorem box19941_18_gram51_right_eq : splitChild? row19941Orientation.signs box19941_18_gram11_right 0 0 3 11 (-138304980232202) true = box19941_18_gram51_right := by decide +kernel

def box19941_18_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram3_right.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
def box19941_18_gram119_run0 : Option (Grid 12) := box19941_18_gram119_run0Rows.map Grid.ofRows
theorem box19941_18_gram119_run0_eq : (box19941_18_gram3_right.bind (run row19941Orientation.signs 1 0xb731)) = box19941_18_gram119_run0 := by decide +kernel

theorem box19941_18_gram119_run : box19941_18_gram3_right.bind (run row19941Orientation.signs 1 0xb731) = box19941_18_gram119_run0 :=
  box19941_18_gram119_run0_eq

def box19941_18_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram119_run0 0 0 4 11 (69312436210029) false).map Grid.toRows)
def box19941_18_gram119_left : Option (Grid 12) := box19941_18_gram119_leftRows.map Grid.ofRows
theorem box19941_18_gram119_left_eq : splitChild? row19941Orientation.signs box19941_18_gram119_run0 0 0 4 11 (69312436210029) false = box19941_18_gram119_left := by decide +kernel

def box19941_18_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram119_run0 0 0 4 11 (69312436210029) true).map Grid.toRows)
def box19941_18_gram119_right : Option (Grid 12) := box19941_18_gram119_rightRows.map Grid.ofRows
theorem box19941_18_gram119_right_eq : splitChild? row19941Orientation.signs box19941_18_gram119_run0 0 0 4 11 (69312436210029) true = box19941_18_gram119_right := by decide +kernel

theorem box19941_18_gram120_run : box19941_18_gram119_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram119_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram119_left

def box19941_18_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram119_left 0 0 1 11 (92309950884086) false).map Grid.toRows)
def box19941_18_gram120_left : Option (Grid 12) := box19941_18_gram120_leftRows.map Grid.ofRows
theorem box19941_18_gram120_left_eq : splitChild? row19941Orientation.signs box19941_18_gram119_left 0 0 1 11 (92309950884086) false = box19941_18_gram120_left := by decide +kernel

def box19941_18_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram119_left 0 0 1 11 (92309950884086) true).map Grid.toRows)
def box19941_18_gram120_right : Option (Grid 12) := box19941_18_gram120_rightRows.map Grid.ofRows
theorem box19941_18_gram120_right_eq : splitChild? row19941Orientation.signs box19941_18_gram119_left 0 0 1 11 (92309950884086) true = box19941_18_gram120_right := by decide +kernel

def box19941_18_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram120_left.bind (run row19941Orientation.signs 4 0xb652b251b051b731))).map Grid.toRows)
def box19941_18_gram121_run0 : Option (Grid 12) := box19941_18_gram121_run0Rows.map Grid.ofRows
theorem box19941_18_gram121_run0_eq : (box19941_18_gram120_left.bind (run row19941Orientation.signs 4 0xb652b251b051b731)) = box19941_18_gram121_run0 := by decide +kernel

theorem box19941_18_gram121_run : box19941_18_gram120_left.bind (run row19941Orientation.signs 4 0xb652b251b051b731) = box19941_18_gram121_run0 :=
  box19941_18_gram121_run0_eq

def box19941_18_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram121_run0 0 0 4 11 (46314921535971) false).map Grid.toRows)
def box19941_18_gram121_left : Option (Grid 12) := box19941_18_gram121_leftRows.map Grid.ofRows
theorem box19941_18_gram121_left_eq : splitChild? row19941Orientation.signs box19941_18_gram121_run0 0 0 4 11 (46314921535971) false = box19941_18_gram121_left := by decide +kernel

def box19941_18_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram121_run0 0 0 4 11 (46314921535971) true).map Grid.toRows)
def box19941_18_gram121_right : Option (Grid 12) := box19941_18_gram121_rightRows.map Grid.ofRows
theorem box19941_18_gram121_right_eq : splitChild? row19941Orientation.signs box19941_18_gram121_run0 0 0 4 11 (46314921535971) true = box19941_18_gram121_right := by decide +kernel

def box19941_18_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram1_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
def box19941_18_gram165_run0 : Option (Grid 12) := box19941_18_gram165_run0Rows.map Grid.ofRows
theorem box19941_18_gram165_run0_eq : (box19941_18_gram1_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_18_gram165_run0 := by decide +kernel

theorem box19941_18_gram165_run : box19941_18_gram1_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_18_gram165_run0 :=
  box19941_18_gram165_run0_eq

def box19941_18_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram165_run0 0 0 4 11 (115307465558144) false).map Grid.toRows)
def box19941_18_gram165_left : Option (Grid 12) := box19941_18_gram165_leftRows.map Grid.ofRows
theorem box19941_18_gram165_left_eq : splitChild? row19941Orientation.signs box19941_18_gram165_run0 0 0 4 11 (115307465558144) false = box19941_18_gram165_left := by decide +kernel

def box19941_18_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram165_run0 0 0 4 11 (115307465558144) true).map Grid.toRows)
def box19941_18_gram165_right : Option (Grid 12) := box19941_18_gram165_rightRows.map Grid.ofRows
theorem box19941_18_gram165_right_eq : splitChild? row19941Orientation.signs box19941_18_gram165_run0 0 0 4 11 (115307465558144) true = box19941_18_gram165_right := by decide +kernel

theorem box19941_18_gram166_run : box19941_18_gram165_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram165_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram165_left

def box19941_18_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram165_left 0 0 1 11 (69312436210029) false).map Grid.toRows)
def box19941_18_gram166_left : Option (Grid 12) := box19941_18_gram166_leftRows.map Grid.ofRows
theorem box19941_18_gram166_left_eq : splitChild? row19941Orientation.signs box19941_18_gram165_left 0 0 1 11 (69312436210029) false = box19941_18_gram166_left := by decide +kernel

def box19941_18_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram165_left 0 0 1 11 (69312436210029) true).map Grid.toRows)
def box19941_18_gram166_right : Option (Grid 12) := box19941_18_gram166_rightRows.map Grid.ofRows
theorem box19941_18_gram166_right_eq : splitChild? row19941Orientation.signs box19941_18_gram165_left 0 0 1 11 (69312436210029) true = box19941_18_gram166_right := by decide +kernel

def box19941_18_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram166_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
def box19941_18_gram204_run0 : Option (Grid 12) := box19941_18_gram204_run0Rows.map Grid.ofRows
theorem box19941_18_gram204_run0_eq : (box19941_18_gram166_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_18_gram204_run0 := by decide +kernel

theorem box19941_18_gram204_run : box19941_18_gram166_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_18_gram204_run0 :=
  box19941_18_gram204_run0_eq

def box19941_18_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram204_run0 0 0 3 11 (-69312436210029) false).map Grid.toRows)
def box19941_18_gram204_left : Option (Grid 12) := box19941_18_gram204_leftRows.map Grid.ofRows
theorem box19941_18_gram204_left_eq : splitChild? row19941Orientation.signs box19941_18_gram204_run0 0 0 3 11 (-69312436210029) false = box19941_18_gram204_left := by decide +kernel

def box19941_18_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram204_run0 0 0 3 11 (-69312436210029) true).map Grid.toRows)
def box19941_18_gram204_right : Option (Grid 12) := box19941_18_gram204_rightRows.map Grid.ofRows
theorem box19941_18_gram204_right_eq : splitChild? row19941Orientation.signs box19941_18_gram204_run0 0 0 3 11 (-69312436210029) true = box19941_18_gram204_right := by decide +kernel

theorem box19941_18_gram205_run : box19941_18_gram204_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram204_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram204_left

def box19941_18_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram204_left 0 0 4 11 (69312436210029) false).map Grid.toRows)
def box19941_18_gram205_left : Option (Grid 12) := box19941_18_gram205_leftRows.map Grid.ofRows
theorem box19941_18_gram205_left_eq : splitChild? row19941Orientation.signs box19941_18_gram204_left 0 0 4 11 (69312436210029) false = box19941_18_gram205_left := by decide +kernel

def box19941_18_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram204_left 0 0 4 11 (69312436210029) true).map Grid.toRows)
def box19941_18_gram205_right : Option (Grid 12) := box19941_18_gram205_rightRows.map Grid.ofRows
theorem box19941_18_gram205_right_eq : splitChild? row19941Orientation.signs box19941_18_gram204_left 0 0 4 11 (69312436210029) true = box19941_18_gram205_right := by decide +kernel

theorem box19941_18_gram206_run : box19941_18_gram205_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram205_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram205_left

def box19941_18_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram205_left 0 0 1 11 (92309950884086) false).map Grid.toRows)
def box19941_18_gram206_left : Option (Grid 12) := box19941_18_gram206_leftRows.map Grid.ofRows
theorem box19941_18_gram206_left_eq : splitChild? row19941Orientation.signs box19941_18_gram205_left 0 0 1 11 (92309950884086) false = box19941_18_gram206_left := by decide +kernel

def box19941_18_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram205_left 0 0 1 11 (92309950884086) true).map Grid.toRows)
def box19941_18_gram206_right : Option (Grid 12) := box19941_18_gram206_rightRows.map Grid.ofRows
theorem box19941_18_gram206_right_eq : splitChild? row19941Orientation.signs box19941_18_gram205_left 0 0 1 11 (92309950884086) true = box19941_18_gram206_right := by decide +kernel

def box19941_18_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram0_right.bind (run row19941Orientation.signs 26 0x6032657161203210605275325021213032107253615321536032213032102153213032102153213032102153b351b25121303210))).map Grid.toRows)
def box19941_18_gram288_run0 : Option (Grid 12) := box19941_18_gram288_run0Rows.map Grid.ofRows
theorem box19941_18_gram288_run0_eq : (box19941_18_gram0_right.bind (run row19941Orientation.signs 26 0x6032657161203210605275325021213032107253615321536032213032102153213032102153213032102153b351b25121303210)) = box19941_18_gram288_run0 := by decide +kernel

theorem box19941_18_gram288_run : box19941_18_gram0_right.bind (run row19941Orientation.signs 26 0x6032657161203210605275325021213032107253615321536032213032102153213032102153213032102153b351b25121303210) = box19941_18_gram288_run0 :=
  box19941_18_gram288_run0_eq

def box19941_18_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram288_run0 0 0 4 11 (115307465558144) false).map Grid.toRows)
def box19941_18_gram288_left : Option (Grid 12) := box19941_18_gram288_leftRows.map Grid.ofRows
theorem box19941_18_gram288_left_eq : splitChild? row19941Orientation.signs box19941_18_gram288_run0 0 0 4 11 (115307465558144) false = box19941_18_gram288_left := by decide +kernel

def box19941_18_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram288_run0 0 0 4 11 (115307465558144) true).map Grid.toRows)
def box19941_18_gram288_right : Option (Grid 12) := box19941_18_gram288_rightRows.map Grid.ofRows
theorem box19941_18_gram288_right_eq : splitChild? row19941Orientation.signs box19941_18_gram288_run0 0 0 4 11 (115307465558144) true = box19941_18_gram288_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
