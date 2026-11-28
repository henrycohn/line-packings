module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30498 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30498_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30498Pattern row30498Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box30498_12_start : Option (Grid 12) := box30498_12_startRows.map Grid.ofRows
theorem box30498_12_start_eq : (some (angleStart row30498Pattern row30498Cuts (208221114021707, 208590549928640))) = box30498_12_start := by decide +kernel

def box30498_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_start.bind (run row30498Orientation.signs 2 0x54979574))).map Grid.toRows)
def box30498_12_gram0_run0 : Option (Grid 12) := box30498_12_gram0_run0Rows.map Grid.ofRows
theorem box30498_12_gram0_run0_eq : (box30498_12_start.bind (run row30498Orientation.signs 2 0x54979574)) = box30498_12_gram0_run0 := by decide +kernel

theorem box30498_12_gram0_run : box30498_12_start.bind (run row30498Orientation.signs 2 0x54979574) = box30498_12_gram0_run0 :=
  box30498_12_gram0_run0_eq

def box30498_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram0_run0 0 0 2 10 (-115134239152676) false).map Grid.toRows)
def box30498_12_gram0_left : Option (Grid 12) := box30498_12_gram0_leftRows.map Grid.ofRows
theorem box30498_12_gram0_left_eq : splitChild? row30498Orientation.signs box30498_12_gram0_run0 0 0 2 10 (-115134239152676) false = box30498_12_gram0_left := by decide +kernel

def box30498_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram0_run0 0 0 2 10 (-115134239152676) true).map Grid.toRows)
def box30498_12_gram0_right : Option (Grid 12) := box30498_12_gram0_rightRows.map Grid.ofRows
theorem box30498_12_gram0_right_eq : splitChild? row30498Orientation.signs box30498_12_gram0_run0 0 0 2 10 (-115134239152676) true = box30498_12_gram0_right := by decide +kernel

def box30498_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram0_right.bind (run row30498Orientation.signs 1 0xa062))).map Grid.toRows)
def box30498_12_gram2_run0 : Option (Grid 12) := box30498_12_gram2_run0Rows.map Grid.ofRows
theorem box30498_12_gram2_run0_eq : (box30498_12_gram0_right.bind (run row30498Orientation.signs 1 0xa062)) = box30498_12_gram2_run0 := by decide +kernel

theorem box30498_12_gram2_run : box30498_12_gram0_right.bind (run row30498Orientation.signs 1 0xa062) = box30498_12_gram2_run0 :=
  box30498_12_gram2_run0_eq

def box30498_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram2_run0 0 0 5 10 (97601671091274) false).map Grid.toRows)
def box30498_12_gram2_left : Option (Grid 12) := box30498_12_gram2_leftRows.map Grid.ofRows
theorem box30498_12_gram2_left_eq : splitChild? row30498Orientation.signs box30498_12_gram2_run0 0 0 5 10 (97601671091274) false = box30498_12_gram2_left := by decide +kernel

def box30498_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram2_run0 0 0 5 10 (97601671091274) true).map Grid.toRows)
def box30498_12_gram2_right : Option (Grid 12) := box30498_12_gram2_rightRows.map Grid.ofRows
theorem box30498_12_gram2_right_eq : splitChild? row30498Orientation.signs box30498_12_gram2_run0 0 0 5 10 (97601671091274) true = box30498_12_gram2_right := by decide +kernel

theorem box30498_12_gram3_run : box30498_12_gram2_left.bind (run row30498Orientation.signs 0 0x0) = box30498_12_gram2_left :=
  run_from_zero row30498Orientation.signs 0 box30498_12_gram2_left

def box30498_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram2_left 0 0 2 10 (-70861200318567) false).map Grid.toRows)
def box30498_12_gram3_left : Option (Grid 12) := box30498_12_gram3_leftRows.map Grid.ofRows
theorem box30498_12_gram3_left_eq : splitChild? row30498Orientation.signs box30498_12_gram2_left 0 0 2 10 (-70861200318567) false = box30498_12_gram3_left := by decide +kernel

def box30498_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram2_left 0 0 2 10 (-70861200318567) true).map Grid.toRows)
def box30498_12_gram3_right : Option (Grid 12) := box30498_12_gram3_rightRows.map Grid.ofRows
theorem box30498_12_gram3_right_eq : splitChild? row30498Orientation.signs box30498_12_gram2_left 0 0 2 10 (-70861200318567) true = box30498_12_gram3_right := by decide +kernel

def box30498_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram3_left.bind (run row30498Orientation.signs 3 0x70a676a2a082))).map Grid.toRows)
def box30498_12_gram4_run0 : Option (Grid 12) := box30498_12_gram4_run0Rows.map Grid.ofRows
theorem box30498_12_gram4_run0_eq : (box30498_12_gram3_left.bind (run row30498Orientation.signs 3 0x70a676a2a082)) = box30498_12_gram4_run0 := by decide +kernel

theorem box30498_12_gram4_run : box30498_12_gram3_left.bind (run row30498Orientation.signs 3 0x70a676a2a082) = box30498_12_gram4_run0 :=
  box30498_12_gram4_run0_eq

def box30498_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram4_run0 0 0 5 10 (62094916287866) false).map Grid.toRows)
def box30498_12_gram4_left : Option (Grid 12) := box30498_12_gram4_leftRows.map Grid.ofRows
theorem box30498_12_gram4_left_eq : splitChild? row30498Orientation.signs box30498_12_gram4_run0 0 0 5 10 (62094916287866) false = box30498_12_gram4_left := by decide +kernel

def box30498_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram4_run0 0 0 5 10 (62094916287866) true).map Grid.toRows)
def box30498_12_gram4_right : Option (Grid 12) := box30498_12_gram4_rightRows.map Grid.ofRows
theorem box30498_12_gram4_right_eq : splitChild? row30498Orientation.signs box30498_12_gram4_run0 0 0 5 10 (62094916287866) true = box30498_12_gram4_right := by decide +kernel

theorem box30498_12_gram5_run : box30498_12_gram4_left.bind (run row30498Orientation.signs 0 0x0) = box30498_12_gram4_left :=
  run_from_zero row30498Orientation.signs 0 box30498_12_gram4_left

def box30498_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram4_left 0 0 2 10 (-92997719735622) false).map Grid.toRows)
def box30498_12_gram5_left : Option (Grid 12) := box30498_12_gram5_leftRows.map Grid.ofRows
theorem box30498_12_gram5_left_eq : splitChild? row30498Orientation.signs box30498_12_gram4_left 0 0 2 10 (-92997719735622) false = box30498_12_gram5_left := by decide +kernel

def box30498_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram4_left 0 0 2 10 (-92997719735622) true).map Grid.toRows)
def box30498_12_gram5_right : Option (Grid 12) := box30498_12_gram5_rightRows.map Grid.ofRows
theorem box30498_12_gram5_right_eq : splitChild? row30498Orientation.signs box30498_12_gram4_left 0 0 2 10 (-92997719735622) true = box30498_12_gram5_right := by decide +kernel

theorem box30498_12_gram30_run : box30498_12_gram4_right.bind (run row30498Orientation.signs 0 0x0) = box30498_12_gram4_right :=
  run_from_zero row30498Orientation.signs 0 box30498_12_gram4_right

def box30498_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram4_right 0 0 2 10 (-92997719735622) false).map Grid.toRows)
def box30498_12_gram30_left : Option (Grid 12) := box30498_12_gram30_leftRows.map Grid.ofRows
theorem box30498_12_gram30_left_eq : splitChild? row30498Orientation.signs box30498_12_gram4_right 0 0 2 10 (-92997719735622) false = box30498_12_gram30_left := by decide +kernel

def box30498_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram4_right 0 0 2 10 (-92997719735622) true).map Grid.toRows)
def box30498_12_gram30_right : Option (Grid 12) := box30498_12_gram30_rightRows.map Grid.ofRows
theorem box30498_12_gram30_right_eq : splitChild? row30498Orientation.signs box30498_12_gram4_right 0 0 2 10 (-92997719735622) true = box30498_12_gram30_right := by decide +kernel

def box30498_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram30_right.bind (run row30498Orientation.signs 2 0x70a676a2))).map Grid.toRows)
def box30498_12_gram48_run0 : Option (Grid 12) := box30498_12_gram48_run0Rows.map Grid.ofRows
theorem box30498_12_gram48_run0_eq : (box30498_12_gram30_right.bind (run row30498Orientation.signs 2 0x70a676a2)) = box30498_12_gram48_run0 := by decide +kernel

theorem box30498_12_gram48_run : box30498_12_gram30_right.bind (run row30498Orientation.signs 2 0x70a676a2) = box30498_12_gram48_run0 :=
  box30498_12_gram48_run0_eq

def box30498_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram48_run0 0 0 5 10 (79848293689570) false).map Grid.toRows)
def box30498_12_gram48_left : Option (Grid 12) := box30498_12_gram48_leftRows.map Grid.ofRows
theorem box30498_12_gram48_left_eq : splitChild? row30498Orientation.signs box30498_12_gram48_run0 0 0 5 10 (79848293689570) false = box30498_12_gram48_left := by decide +kernel

def box30498_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram48_run0 0 0 5 10 (79848293689570) true).map Grid.toRows)
def box30498_12_gram48_right : Option (Grid 12) := box30498_12_gram48_rightRows.map Grid.ofRows
theorem box30498_12_gram48_right_eq : splitChild? row30498Orientation.signs box30498_12_gram48_run0 0 0 5 10 (79848293689570) true = box30498_12_gram48_right := by decide +kernel

def box30498_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram48_left.bind (run row30498Orientation.signs 3 0x876265a775a2))).map Grid.toRows)
def box30498_12_gram49_run0 : Option (Grid 12) := box30498_12_gram49_run0Rows.map Grid.ofRows
theorem box30498_12_gram49_run0_eq : (box30498_12_gram48_left.bind (run row30498Orientation.signs 3 0x876265a775a2)) = box30498_12_gram49_run0 := by decide +kernel

theorem box30498_12_gram49_run : box30498_12_gram48_left.bind (run row30498Orientation.signs 3 0x876265a775a2) = box30498_12_gram49_run0 :=
  box30498_12_gram49_run0_eq

def box30498_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram49_run0 0 0 2 10 (-81929460027095) false).map Grid.toRows)
def box30498_12_gram49_left : Option (Grid 12) := box30498_12_gram49_leftRows.map Grid.ofRows
theorem box30498_12_gram49_left_eq : splitChild? row30498Orientation.signs box30498_12_gram49_run0 0 0 2 10 (-81929460027095) false = box30498_12_gram49_left := by decide +kernel

def box30498_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram49_run0 0 0 2 10 (-81929460027095) true).map Grid.toRows)
def box30498_12_gram49_right : Option (Grid 12) := box30498_12_gram49_rightRows.map Grid.ofRows
theorem box30498_12_gram49_right_eq : splitChild? row30498Orientation.signs box30498_12_gram49_run0 0 0 2 10 (-81929460027095) true = box30498_12_gram49_right := by decide +kernel

def box30498_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram48_right.bind (run row30498Orientation.signs 3 0xb7628762b2a5))).map Grid.toRows)
def box30498_12_gram66_run0 : Option (Grid 12) := box30498_12_gram66_run0Rows.map Grid.ofRows
theorem box30498_12_gram66_run0_eq : (box30498_12_gram48_right.bind (run row30498Orientation.signs 3 0xb7628762b2a5)) = box30498_12_gram66_run0 := by decide +kernel

theorem box30498_12_gram66_run : box30498_12_gram48_right.bind (run row30498Orientation.signs 3 0xb7628762b2a5) = box30498_12_gram66_run0 :=
  box30498_12_gram66_run0_eq

def box30498_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram66_run0 0 0 2 10 (-81929460027095) false).map Grid.toRows)
def box30498_12_gram66_left : Option (Grid 12) := box30498_12_gram66_leftRows.map Grid.ofRows
theorem box30498_12_gram66_left_eq : splitChild? row30498Orientation.signs box30498_12_gram66_run0 0 0 2 10 (-81929460027095) false = box30498_12_gram66_left := by decide +kernel

def box30498_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram66_run0 0 0 2 10 (-81929460027095) true).map Grid.toRows)
def box30498_12_gram66_right : Option (Grid 12) := box30498_12_gram66_rightRows.map Grid.ofRows
theorem box30498_12_gram66_right_eq : splitChild? row30498Orientation.signs box30498_12_gram66_run0 0 0 2 10 (-81929460027095) true = box30498_12_gram66_right := by decide +kernel

def box30498_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram66_right.bind (run row30498Orientation.signs 3 0x65a775a2a072))).map Grid.toRows)
def box30498_12_gram82_run0 : Option (Grid 12) := box30498_12_gram82_run0Rows.map Grid.ofRows
theorem box30498_12_gram82_run0_eq : (box30498_12_gram66_right.bind (run row30498Orientation.signs 3 0x65a775a2a072)) = box30498_12_gram82_run0 := by decide +kernel

theorem box30498_12_gram82_run : box30498_12_gram66_right.bind (run row30498Orientation.signs 3 0x65a775a2a072) = box30498_12_gram82_run0 :=
  box30498_12_gram82_run0_eq

def box30498_12_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram82_run0 0 0 5 10 (88724982390422) false).map Grid.toRows)
def box30498_12_gram82_left : Option (Grid 12) := box30498_12_gram82_leftRows.map Grid.ofRows
theorem box30498_12_gram82_left_eq : splitChild? row30498Orientation.signs box30498_12_gram82_run0 0 0 5 10 (88724982390422) false = box30498_12_gram82_left := by decide +kernel

def box30498_12_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram82_run0 0 0 5 10 (88724982390422) true).map Grid.toRows)
def box30498_12_gram82_right : Option (Grid 12) := box30498_12_gram82_rightRows.map Grid.ofRows
theorem box30498_12_gram82_right_eq : splitChild? row30498Orientation.signs box30498_12_gram82_run0 0 0 5 10 (88724982390422) true = box30498_12_gram82_right := by decide +kernel

def box30498_12_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram2_right.bind (run row30498Orientation.signs 1 0xa375))).map Grid.toRows)
def box30498_12_gram106_run0 : Option (Grid 12) := box30498_12_gram106_run0Rows.map Grid.ofRows
theorem box30498_12_gram106_run0_eq : (box30498_12_gram2_right.bind (run row30498Orientation.signs 1 0xa375)) = box30498_12_gram106_run0 := by decide +kernel

theorem box30498_12_gram106_run : box30498_12_gram2_right.bind (run row30498Orientation.signs 1 0xa375) = box30498_12_gram106_run0 :=
  box30498_12_gram106_run0_eq

def box30498_12_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram106_run0 0 0 2 10 (-70861200318567) false).map Grid.toRows)
def box30498_12_gram106_left : Option (Grid 12) := box30498_12_gram106_leftRows.map Grid.ofRows
theorem box30498_12_gram106_left_eq : splitChild? row30498Orientation.signs box30498_12_gram106_run0 0 0 2 10 (-70861200318567) false = box30498_12_gram106_left := by decide +kernel

def box30498_12_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram106_run0 0 0 2 10 (-70861200318567) true).map Grid.toRows)
def box30498_12_gram106_right : Option (Grid 12) := box30498_12_gram106_rightRows.map Grid.ofRows
theorem box30498_12_gram106_right_eq : splitChild? row30498Orientation.signs box30498_12_gram106_run0 0 0 2 10 (-70861200318567) true = box30498_12_gram106_right := by decide +kernel

def box30498_12_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram106_left.bind (run row30498Orientation.signs 2 0x703232a7))).map Grid.toRows)
def box30498_12_gram107_run0 : Option (Grid 12) := box30498_12_gram107_run0Rows.map Grid.ofRows
theorem box30498_12_gram107_run0_eq : (box30498_12_gram106_left.bind (run row30498Orientation.signs 2 0x703232a7)) = box30498_12_gram107_run0 := by decide +kernel

theorem box30498_12_gram107_run : box30498_12_gram106_left.bind (run row30498Orientation.signs 2 0x703232a7) = box30498_12_gram107_run0 :=
  box30498_12_gram107_run0_eq

def box30498_12_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram107_run0 0 0 5 10 (128454608055307) false).map Grid.toRows)
def box30498_12_gram107_left : Option (Grid 12) := box30498_12_gram107_leftRows.map Grid.ofRows
theorem box30498_12_gram107_left_eq : splitChild? row30498Orientation.signs box30498_12_gram107_run0 0 0 5 10 (128454608055307) false = box30498_12_gram107_left := by decide +kernel

def box30498_12_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram107_run0 0 0 5 10 (128454608055307) true).map Grid.toRows)
def box30498_12_gram107_right : Option (Grid 12) := box30498_12_gram107_rightRows.map Grid.ofRows
theorem box30498_12_gram107_right_eq : splitChild? row30498Orientation.signs box30498_12_gram107_run0 0 0 5 10 (128454608055307) true = box30498_12_gram107_right := by decide +kernel

theorem box30498_12_gram108_run : box30498_12_gram107_left.bind (run row30498Orientation.signs 0 0x0) = box30498_12_gram107_left :=
  run_from_zero row30498Orientation.signs 0 box30498_12_gram107_left

def box30498_12_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram107_left 0 0 2 10 (-92997719735622) false).map Grid.toRows)
def box30498_12_gram108_left : Option (Grid 12) := box30498_12_gram108_leftRows.map Grid.ofRows
theorem box30498_12_gram108_left_eq : splitChild? row30498Orientation.signs box30498_12_gram107_left 0 0 2 10 (-92997719735622) false = box30498_12_gram108_left := by decide +kernel

def box30498_12_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram107_left 0 0 2 10 (-92997719735622) true).map Grid.toRows)
def box30498_12_gram108_right : Option (Grid 12) := box30498_12_gram108_rightRows.map Grid.ofRows
theorem box30498_12_gram108_right_eq : splitChild? row30498Orientation.signs box30498_12_gram107_left 0 0 2 10 (-92997719735622) true = box30498_12_gram108_right := by decide +kernel

def box30498_12_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram108_right.bind (run row30498Orientation.signs 1 0x76a2))).map Grid.toRows)
def box30498_12_gram110_run0 : Option (Grid 12) := box30498_12_gram110_run0Rows.map Grid.ofRows
theorem box30498_12_gram110_run0_eq : (box30498_12_gram108_right.bind (run row30498Orientation.signs 1 0x76a2)) = box30498_12_gram110_run0 := by decide +kernel

theorem box30498_12_gram110_run : box30498_12_gram108_right.bind (run row30498Orientation.signs 1 0x76a2) = box30498_12_gram110_run0 :=
  box30498_12_gram110_run0_eq

def box30498_12_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram110_run0 0 0 5 10 (113028139573290) false).map Grid.toRows)
def box30498_12_gram110_left : Option (Grid 12) := box30498_12_gram110_leftRows.map Grid.ofRows
theorem box30498_12_gram110_left_eq : splitChild? row30498Orientation.signs box30498_12_gram110_run0 0 0 5 10 (113028139573290) false = box30498_12_gram110_left := by decide +kernel

def box30498_12_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram110_run0 0 0 5 10 (113028139573290) true).map Grid.toRows)
def box30498_12_gram110_right : Option (Grid 12) := box30498_12_gram110_rightRows.map Grid.ofRows
theorem box30498_12_gram110_right_eq : splitChild? row30498Orientation.signs box30498_12_gram110_run0 0 0 5 10 (113028139573290) true = box30498_12_gram110_right := by decide +kernel

theorem box30498_12_gram111_run : box30498_12_gram110_left.bind (run row30498Orientation.signs 0 0x0) = box30498_12_gram110_left :=
  run_from_zero row30498Orientation.signs 0 box30498_12_gram110_left

def box30498_12_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram110_left 0 0 2 10 (-81929460027095) false).map Grid.toRows)
def box30498_12_gram111_left : Option (Grid 12) := box30498_12_gram111_leftRows.map Grid.ofRows
theorem box30498_12_gram111_left_eq : splitChild? row30498Orientation.signs box30498_12_gram110_left 0 0 2 10 (-81929460027095) false = box30498_12_gram111_left := by decide +kernel

def box30498_12_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram110_left 0 0 2 10 (-81929460027095) true).map Grid.toRows)
def box30498_12_gram111_right : Option (Grid 12) := box30498_12_gram111_rightRows.map Grid.ofRows
theorem box30498_12_gram111_right_eq : splitChild? row30498Orientation.signs box30498_12_gram110_left 0 0 2 10 (-81929460027095) true = box30498_12_gram111_right := by decide +kernel

def box30498_12_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram111_right.bind (run row30498Orientation.signs 2 0x876292a7))).map Grid.toRows)
def box30498_12_gram121_run0 : Option (Grid 12) := box30498_12_gram121_run0Rows.map Grid.ofRows
theorem box30498_12_gram121_run0_eq : (box30498_12_gram111_right.bind (run row30498Orientation.signs 2 0x876292a7)) = box30498_12_gram121_run0 := by decide +kernel

theorem box30498_12_gram121_run : box30498_12_gram111_right.bind (run row30498Orientation.signs 2 0x876292a7) = box30498_12_gram121_run0 :=
  box30498_12_gram121_run0_eq

def box30498_12_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram121_run0 0 0 5 10 (105314905332282) false).map Grid.toRows)
def box30498_12_gram121_left : Option (Grid 12) := box30498_12_gram121_leftRows.map Grid.ofRows
theorem box30498_12_gram121_left_eq : splitChild? row30498Orientation.signs box30498_12_gram121_run0 0 0 5 10 (105314905332282) false = box30498_12_gram121_left := by decide +kernel

def box30498_12_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram121_run0 0 0 5 10 (105314905332282) true).map Grid.toRows)
def box30498_12_gram121_right : Option (Grid 12) := box30498_12_gram121_rightRows.map Grid.ofRows
theorem box30498_12_gram121_right_eq : splitChild? row30498Orientation.signs box30498_12_gram121_run0 0 0 5 10 (105314905332282) true = box30498_12_gram121_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
