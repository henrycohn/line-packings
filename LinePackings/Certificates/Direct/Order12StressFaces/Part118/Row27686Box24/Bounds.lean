module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_24_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (208221114021707, 208405831975173)))).map Grid.toRows)
def box27686_24_start : Option (Grid 12) := box27686_24_startRows.map Grid.ofRows
theorem box27686_24_start_eq : (some (angleStart row27686Pattern row27686Cuts (208221114021707, 208405831975173))) = box27686_24_start := by decide +kernel

def box27686_24_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_start.bind (run row27686Orientation.signs 3 0xb76243909140))).map Grid.toRows)
def box27686_24_gram0_run0 : Option (Grid 12) := box27686_24_gram0_run0Rows.map Grid.ofRows
theorem box27686_24_gram0_run0_eq : (box27686_24_start.bind (run row27686Orientation.signs 3 0xb76243909140)) = box27686_24_gram0_run0 := by decide +kernel

theorem box27686_24_gram0_run : box27686_24_start.bind (run row27686Orientation.signs 3 0xb76243909140) = box27686_24_gram0_run0 :=
  box27686_24_gram0_run0_eq

def box27686_24_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram0_run0 0 0 3 7 (19262813416483) false).map Grid.toRows)
def box27686_24_gram0_left : Option (Grid 12) := box27686_24_gram0_leftRows.map Grid.ofRows
theorem box27686_24_gram0_left_eq : splitChild? row27686Orientation.signs box27686_24_gram0_run0 0 0 3 7 (19262813416483) false = box27686_24_gram0_left := by decide +kernel

def box27686_24_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram0_run0 0 0 3 7 (19262813416483) true).map Grid.toRows)
def box27686_24_gram0_right : Option (Grid 12) := box27686_24_gram0_rightRows.map Grid.ofRows
theorem box27686_24_gram0_right_eq : splitChild? row27686Orientation.signs box27686_24_gram0_run0 0 0 3 7 (19262813416483) true = box27686_24_gram0_right := by decide +kernel

theorem box27686_24_gram1_run : box27686_24_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram0_left

def box27686_24_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram0_left 0 0 3 7 (-75308695862862) false).map Grid.toRows)
def box27686_24_gram1_left : Option (Grid 12) := box27686_24_gram1_leftRows.map Grid.ofRows
theorem box27686_24_gram1_left_eq : splitChild? row27686Orientation.signs box27686_24_gram0_left 0 0 3 7 (-75308695862862) false = box27686_24_gram1_left := by decide +kernel

def box27686_24_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram0_left 0 0 3 7 (-75308695862862) true).map Grid.toRows)
def box27686_24_gram1_right : Option (Grid 12) := box27686_24_gram1_rightRows.map Grid.ofRows
theorem box27686_24_gram1_right_eq : splitChild? row27686Orientation.signs box27686_24_gram0_left 0 0 3 7 (-75308695862862) true = box27686_24_gram1_right := by decide +kernel

theorem box27686_24_gram29_run : box27686_24_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1_right

def box27686_24_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1_right 0 0 1 7 (-117496996729816) false).map Grid.toRows)
def box27686_24_gram29_left : Option (Grid 12) := box27686_24_gram29_leftRows.map Grid.ofRows
theorem box27686_24_gram29_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1_right 0 0 1 7 (-117496996729816) false = box27686_24_gram29_left := by decide +kernel

def box27686_24_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1_right 0 0 1 7 (-117496996729816) true).map Grid.toRows)
def box27686_24_gram29_right : Option (Grid 12) := box27686_24_gram29_rightRows.map Grid.ofRows
theorem box27686_24_gram29_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1_right 0 0 1 7 (-117496996729816) true = box27686_24_gram29_right := by decide +kernel

theorem box27686_24_gram30_run : box27686_24_gram29_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram29_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram29_left

def box27686_24_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram29_left 0 0 1 10 (117496996729815) false).map Grid.toRows)
def box27686_24_gram30_left : Option (Grid 12) := box27686_24_gram30_leftRows.map Grid.ofRows
theorem box27686_24_gram30_left_eq : splitChild? row27686Orientation.signs box27686_24_gram29_left 0 0 1 10 (117496996729815) false = box27686_24_gram30_left := by decide +kernel

def box27686_24_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram29_left 0 0 1 10 (117496996729815) true).map Grid.toRows)
def box27686_24_gram30_right : Option (Grid 12) := box27686_24_gram30_rightRows.map Grid.ofRows
theorem box27686_24_gram30_right_eq : splitChild? row27686Orientation.signs box27686_24_gram29_left 0 0 1 10 (117496996729815) true = box27686_24_gram30_right := by decide +kernel

theorem box27686_24_gram114_run : box27686_24_gram30_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram30_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram30_right

def box27686_24_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram30_right 0 0 3 7 (-28022941223190) false).map Grid.toRows)
def box27686_24_gram114_left : Option (Grid 12) := box27686_24_gram114_leftRows.map Grid.ofRows
theorem box27686_24_gram114_left_eq : splitChild? row27686Orientation.signs box27686_24_gram30_right 0 0 3 7 (-28022941223190) false = box27686_24_gram114_left := by decide +kernel

def box27686_24_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram30_right 0 0 3 7 (-28022941223190) true).map Grid.toRows)
def box27686_24_gram114_right : Option (Grid 12) := box27686_24_gram114_rightRows.map Grid.ofRows
theorem box27686_24_gram114_right_eq : splitChild? row27686Orientation.signs box27686_24_gram30_right 0 0 3 7 (-28022941223190) true = box27686_24_gram114_right := by decide +kernel

theorem box27686_24_gram156_run : box27686_24_gram114_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram114_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram114_right

def box27686_24_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram114_right 0 0 1 10 (162951414352494) false).map Grid.toRows)
def box27686_24_gram156_left : Option (Grid 12) := box27686_24_gram156_leftRows.map Grid.ofRows
theorem box27686_24_gram156_left_eq : splitChild? row27686Orientation.signs box27686_24_gram114_right 0 0 1 10 (162951414352494) false = box27686_24_gram156_left := by decide +kernel

def box27686_24_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram114_right 0 0 1 10 (162951414352494) true).map Grid.toRows)
def box27686_24_gram156_right : Option (Grid 12) := box27686_24_gram156_rightRows.map Grid.ofRows
theorem box27686_24_gram156_right_eq : splitChild? row27686Orientation.signs box27686_24_gram114_right 0 0 1 10 (162951414352494) true = box27686_24_gram156_right := by decide +kernel

theorem box27686_24_gram157_run : box27686_24_gram156_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram156_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram156_left

def box27686_24_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram156_left 0 0 1 7 (-161611321209616) false).map Grid.toRows)
def box27686_24_gram157_left : Option (Grid 12) := box27686_24_gram157_leftRows.map Grid.ofRows
theorem box27686_24_gram157_left_eq : splitChild? row27686Orientation.signs box27686_24_gram156_left 0 0 1 7 (-161611321209616) false = box27686_24_gram157_left := by decide +kernel

def box27686_24_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram156_left 0 0 1 7 (-161611321209616) true).map Grid.toRows)
def box27686_24_gram157_right : Option (Grid 12) := box27686_24_gram157_rightRows.map Grid.ofRows
theorem box27686_24_gram157_right_eq : splitChild? row27686Orientation.signs box27686_24_gram156_left 0 0 1 7 (-161611321209616) true = box27686_24_gram157_right := by decide +kernel

def box27686_24_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram157_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_24_gram159_run0 : Option (Grid 12) := box27686_24_gram159_run0Rows.map Grid.ofRows
theorem box27686_24_gram159_run0_eq : (box27686_24_gram157_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_24_gram159_run0 := by decide +kernel

theorem box27686_24_gram159_run : box27686_24_gram157_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_24_gram159_run0 :=
  box27686_24_gram159_run0_eq

def box27686_24_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram159_run0 0 0 3 7 (-4380063903354) false).map Grid.toRows)
def box27686_24_gram159_left : Option (Grid 12) := box27686_24_gram159_leftRows.map Grid.ofRows
theorem box27686_24_gram159_left_eq : splitChild? row27686Orientation.signs box27686_24_gram159_run0 0 0 3 7 (-4380063903354) false = box27686_24_gram159_left := by decide +kernel

def box27686_24_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram159_run0 0 0 3 7 (-4380063903354) true).map Grid.toRows)
def box27686_24_gram159_right : Option (Grid 12) := box27686_24_gram159_rightRows.map Grid.ofRows
theorem box27686_24_gram159_right_eq : splitChild? row27686Orientation.signs box27686_24_gram159_run0 0 0 3 7 (-4380063903354) true = box27686_24_gram159_right := by decide +kernel

theorem box27686_24_gram160_run : box27686_24_gram159_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram159_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram159_left

def box27686_24_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram159_left 0 0 1 10 (140224205541154) false).map Grid.toRows)
def box27686_24_gram160_left : Option (Grid 12) := box27686_24_gram160_leftRows.map Grid.ofRows
theorem box27686_24_gram160_left_eq : splitChild? row27686Orientation.signs box27686_24_gram159_left 0 0 1 10 (140224205541154) false = box27686_24_gram160_left := by decide +kernel

def box27686_24_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram159_left 0 0 1 10 (140224205541154) true).map Grid.toRows)
def box27686_24_gram160_right : Option (Grid 12) := box27686_24_gram160_rightRows.map Grid.ofRows
theorem box27686_24_gram160_right_eq : splitChild? row27686Orientation.signs box27686_24_gram159_left 0 0 1 10 (140224205541154) true = box27686_24_gram160_right := by decide +kernel

theorem box27686_24_gram281_run : box27686_24_gram29_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram29_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram29_right

def box27686_24_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram29_right 0 0 1 10 (117496996729815) false).map Grid.toRows)
def box27686_24_gram281_left : Option (Grid 12) := box27686_24_gram281_leftRows.map Grid.ofRows
theorem box27686_24_gram281_left_eq : splitChild? row27686Orientation.signs box27686_24_gram29_right 0 0 1 10 (117496996729815) false = box27686_24_gram281_left := by decide +kernel

def box27686_24_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram29_right 0 0 1 10 (117496996729815) true).map Grid.toRows)
def box27686_24_gram281_right : Option (Grid 12) := box27686_24_gram281_rightRows.map Grid.ofRows
theorem box27686_24_gram281_right_eq : splitChild? row27686Orientation.signs box27686_24_gram29_right 0 0 1 10 (117496996729815) true = box27686_24_gram281_right := by decide +kernel

theorem box27686_24_gram282_run : box27686_24_gram281_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram281_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram281_left

def box27686_24_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram281_left 0 0 3 7 (-28022941223190) false).map Grid.toRows)
def box27686_24_gram282_left : Option (Grid 12) := box27686_24_gram282_leftRows.map Grid.ofRows
theorem box27686_24_gram282_left_eq : splitChild? row27686Orientation.signs box27686_24_gram281_left 0 0 3 7 (-28022941223190) false = box27686_24_gram282_left := by decide +kernel

def box27686_24_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram281_left 0 0 3 7 (-28022941223190) true).map Grid.toRows)
def box27686_24_gram282_right : Option (Grid 12) := box27686_24_gram282_rightRows.map Grid.ofRows
theorem box27686_24_gram282_right_eq : splitChild? row27686Orientation.signs box27686_24_gram281_left 0 0 3 7 (-28022941223190) true = box27686_24_gram282_right := by decide +kernel

def box27686_24_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram282_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
def box27686_24_gram283_run0 : Option (Grid 12) := box27686_24_gram283_run0Rows.map Grid.ofRows
theorem box27686_24_gram283_run0_eq : (box27686_24_gram282_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_24_gram283_run0 := by decide +kernel

theorem box27686_24_gram283_run : box27686_24_gram282_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_24_gram283_run0 :=
  box27686_24_gram283_run0_eq

def box27686_24_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram283_run0 0 0 1 7 (-72042579107137) false).map Grid.toRows)
def box27686_24_gram283_left : Option (Grid 12) := box27686_24_gram283_leftRows.map Grid.ofRows
theorem box27686_24_gram283_left_eq : splitChild? row27686Orientation.signs box27686_24_gram283_run0 0 0 1 7 (-72042579107137) false = box27686_24_gram283_left := by decide +kernel

def box27686_24_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram283_run0 0 0 1 7 (-72042579107137) true).map Grid.toRows)
def box27686_24_gram283_right : Option (Grid 12) := box27686_24_gram283_rightRows.map Grid.ofRows
theorem box27686_24_gram283_right_eq : splitChild? row27686Orientation.signs box27686_24_gram283_run0 0 0 1 7 (-72042579107137) true = box27686_24_gram283_right := by decide +kernel

theorem box27686_24_gram322_run : box27686_24_gram282_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram282_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram282_right

def box27686_24_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram282_right 0 0 1 7 (-72042579107137) false).map Grid.toRows)
def box27686_24_gram322_left : Option (Grid 12) := box27686_24_gram322_leftRows.map Grid.ofRows
theorem box27686_24_gram322_left_eq : splitChild? row27686Orientation.signs box27686_24_gram282_right 0 0 1 7 (-72042579107137) false = box27686_24_gram322_left := by decide +kernel

def box27686_24_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram282_right 0 0 1 7 (-72042579107137) true).map Grid.toRows)
def box27686_24_gram322_right : Option (Grid 12) := box27686_24_gram322_rightRows.map Grid.ofRows
theorem box27686_24_gram322_right_eq : splitChild? row27686Orientation.signs box27686_24_gram282_right 0 0 1 7 (-72042579107137) true = box27686_24_gram322_right := by decide +kernel

theorem box27686_24_gram323_run : box27686_24_gram322_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram322_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram322_left

def box27686_24_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram322_left 0 0 1 10 (72042579107136) false).map Grid.toRows)
def box27686_24_gram323_left : Option (Grid 12) := box27686_24_gram323_leftRows.map Grid.ofRows
theorem box27686_24_gram323_left_eq : splitChild? row27686Orientation.signs box27686_24_gram322_left 0 0 1 10 (72042579107136) false = box27686_24_gram323_left := by decide +kernel

def box27686_24_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram322_left 0 0 1 10 (72042579107136) true).map Grid.toRows)
def box27686_24_gram323_right : Option (Grid 12) := box27686_24_gram323_rightRows.map Grid.ofRows
theorem box27686_24_gram323_right_eq : splitChild? row27686Orientation.signs box27686_24_gram322_left 0 0 1 10 (72042579107136) true = box27686_24_gram323_right := by decide +kernel

theorem box27686_24_gram341_run : box27686_24_gram323_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram323_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram323_right

def box27686_24_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram323_right 0 0 3 7 (-4380063903354) false).map Grid.toRows)
def box27686_24_gram341_left : Option (Grid 12) := box27686_24_gram341_leftRows.map Grid.ofRows
theorem box27686_24_gram341_left_eq : splitChild? row27686Orientation.signs box27686_24_gram323_right 0 0 3 7 (-4380063903354) false = box27686_24_gram341_left := by decide +kernel

def box27686_24_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram323_right 0 0 3 7 (-4380063903354) true).map Grid.toRows)
def box27686_24_gram341_right : Option (Grid 12) := box27686_24_gram341_rightRows.map Grid.ofRows
theorem box27686_24_gram341_right_eq : splitChild? row27686Orientation.signs box27686_24_gram323_right 0 0 3 7 (-4380063903354) true = box27686_24_gram341_right := by decide +kernel

theorem box27686_24_gram342_run : box27686_24_gram341_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram341_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram341_left

def box27686_24_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram341_left 0 0 1 7 (-94769787918477) false).map Grid.toRows)
def box27686_24_gram342_left : Option (Grid 12) := box27686_24_gram342_leftRows.map Grid.ofRows
theorem box27686_24_gram342_left_eq : splitChild? row27686Orientation.signs box27686_24_gram341_left 0 0 1 7 (-94769787918477) false = box27686_24_gram342_left := by decide +kernel

def box27686_24_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram341_left 0 0 1 7 (-94769787918477) true).map Grid.toRows)
def box27686_24_gram342_right : Option (Grid 12) := box27686_24_gram342_rightRows.map Grid.ofRows
theorem box27686_24_gram342_right_eq : splitChild? row27686Orientation.signs box27686_24_gram341_left 0 0 1 7 (-94769787918477) true = box27686_24_gram342_right := by decide +kernel

def box27686_24_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram322_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_24_gram386_run0 : Option (Grid 12) := box27686_24_gram386_run0Rows.map Grid.ofRows
theorem box27686_24_gram386_run0_eq : (box27686_24_gram322_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_24_gram386_run0 := by decide +kernel

theorem box27686_24_gram386_run : box27686_24_gram322_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_24_gram386_run0 :=
  box27686_24_gram386_run0_eq

def box27686_24_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram386_run0 0 0 1 10 (72042579107136) false).map Grid.toRows)
def box27686_24_gram386_left : Option (Grid 12) := box27686_24_gram386_leftRows.map Grid.ofRows
theorem box27686_24_gram386_left_eq : splitChild? row27686Orientation.signs box27686_24_gram386_run0 0 0 1 10 (72042579107136) false = box27686_24_gram386_left := by decide +kernel

def box27686_24_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram386_run0 0 0 1 10 (72042579107136) true).map Grid.toRows)
def box27686_24_gram386_right : Option (Grid 12) := box27686_24_gram386_rightRows.map Grid.ofRows
theorem box27686_24_gram386_right_eq : splitChild? row27686Orientation.signs box27686_24_gram386_run0 0 0 1 10 (72042579107136) true = box27686_24_gram386_right := by decide +kernel

theorem box27686_24_gram387_run : box27686_24_gram386_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram386_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram386_left

def box27686_24_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram386_left 0 0 3 7 (-4380063903354) false).map Grid.toRows)
def box27686_24_gram387_left : Option (Grid 12) := box27686_24_gram387_leftRows.map Grid.ofRows
theorem box27686_24_gram387_left_eq : splitChild? row27686Orientation.signs box27686_24_gram386_left 0 0 3 7 (-4380063903354) false = box27686_24_gram387_left := by decide +kernel

def box27686_24_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram386_left 0 0 3 7 (-4380063903354) true).map Grid.toRows)
def box27686_24_gram387_right : Option (Grid 12) := box27686_24_gram387_rightRows.map Grid.ofRows
theorem box27686_24_gram387_right_eq : splitChild? row27686Orientation.signs box27686_24_gram386_left 0 0 3 7 (-4380063903354) true = box27686_24_gram387_right := by decide +kernel

theorem box27686_24_gram404_run : box27686_24_gram386_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram386_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram386_right

def box27686_24_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram386_right 0 0 3 7 (-4380063903354) false).map Grid.toRows)
def box27686_24_gram404_left : Option (Grid 12) := box27686_24_gram404_leftRows.map Grid.ofRows
theorem box27686_24_gram404_left_eq : splitChild? row27686Orientation.signs box27686_24_gram386_right 0 0 3 7 (-4380063903354) false = box27686_24_gram404_left := by decide +kernel

def box27686_24_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram386_right 0 0 3 7 (-4380063903354) true).map Grid.toRows)
def box27686_24_gram404_right : Option (Grid 12) := box27686_24_gram404_rightRows.map Grid.ofRows
theorem box27686_24_gram404_right_eq : splitChild? row27686Orientation.signs box27686_24_gram386_right 0 0 3 7 (-4380063903354) true = box27686_24_gram404_right := by decide +kernel

def box27686_24_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram404_left.bind (run row27686Orientation.signs 17 0x21732130321021732130321087a3217321303210217332102173213075a3a3713270))).map Grid.toRows)
def box27686_24_gram405_run0 : Option (Grid 12) := box27686_24_gram405_run0Rows.map Grid.ofRows
theorem box27686_24_gram405_run0_eq : (box27686_24_gram404_left.bind (run row27686Orientation.signs 17 0x21732130321021732130321087a3217321303210217332102173213075a3a3713270)) = box27686_24_gram405_run0 := by decide +kernel

theorem box27686_24_gram405_run : box27686_24_gram404_left.bind (run row27686Orientation.signs 17 0x21732130321021732130321087a3217321303210217332102173213075a3a3713270) = box27686_24_gram405_run0 :=
  box27686_24_gram405_run0_eq

def box27686_24_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram405_run0 0 0 1 10 (94769787918475) false).map Grid.toRows)
def box27686_24_gram405_left : Option (Grid 12) := box27686_24_gram405_leftRows.map Grid.ofRows
theorem box27686_24_gram405_left_eq : splitChild? row27686Orientation.signs box27686_24_gram405_run0 0 0 1 10 (94769787918475) false = box27686_24_gram405_left := by decide +kernel

def box27686_24_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram405_run0 0 0 1 10 (94769787918475) true).map Grid.toRows)
def box27686_24_gram405_right : Option (Grid 12) := box27686_24_gram405_rightRows.map Grid.ofRows
theorem box27686_24_gram405_right_eq : splitChild? row27686Orientation.signs box27686_24_gram405_run0 0 0 1 10 (94769787918475) true = box27686_24_gram405_right := by decide +kernel

def box27686_24_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram404_right.bind (run row27686Orientation.signs 1 0x3270))).map Grid.toRows)
def box27686_24_gram424_run0 : Option (Grid 12) := box27686_24_gram424_run0Rows.map Grid.ofRows
theorem box27686_24_gram424_run0_eq : (box27686_24_gram404_right.bind (run row27686Orientation.signs 1 0x3270)) = box27686_24_gram424_run0 := by decide +kernel

theorem box27686_24_gram424_run : box27686_24_gram404_right.bind (run row27686Orientation.signs 1 0x3270) = box27686_24_gram424_run0 :=
  box27686_24_gram424_run0_eq

def box27686_24_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram424_run0 0 0 1 7 (-49315370295798) false).map Grid.toRows)
def box27686_24_gram424_left : Option (Grid 12) := box27686_24_gram424_leftRows.map Grid.ofRows
theorem box27686_24_gram424_left_eq : splitChild? row27686Orientation.signs box27686_24_gram424_run0 0 0 1 7 (-49315370295798) false = box27686_24_gram424_left := by decide +kernel

def box27686_24_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram424_run0 0 0 1 7 (-49315370295798) true).map Grid.toRows)
def box27686_24_gram424_right : Option (Grid 12) := box27686_24_gram424_rightRows.map Grid.ofRows
theorem box27686_24_gram424_right_eq : splitChild? row27686Orientation.signs box27686_24_gram424_run0 0 0 1 7 (-49315370295798) true = box27686_24_gram424_right := by decide +kernel

def box27686_24_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram424_left.bind (run row27686Orientation.signs 7 0x3210217370329230213087a3a371))).map Grid.toRows)
def box27686_24_gram425_run0 : Option (Grid 12) := box27686_24_gram425_run0Rows.map Grid.ofRows
theorem box27686_24_gram425_run0_eq : (box27686_24_gram424_left.bind (run row27686Orientation.signs 7 0x3210217370329230213087a3a371)) = box27686_24_gram425_run0 := by decide +kernel

theorem box27686_24_gram425_run : box27686_24_gram424_left.bind (run row27686Orientation.signs 7 0x3210217370329230213087a3a371) = box27686_24_gram425_run0 :=
  box27686_24_gram425_run0_eq

def box27686_24_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram425_run0 0 0 1 10 (94769787918475) false).map Grid.toRows)
def box27686_24_gram425_left : Option (Grid 12) := box27686_24_gram425_leftRows.map Grid.ofRows
theorem box27686_24_gram425_left_eq : splitChild? row27686Orientation.signs box27686_24_gram425_run0 0 0 1 10 (94769787918475) false = box27686_24_gram425_left := by decide +kernel

def box27686_24_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram425_run0 0 0 1 10 (94769787918475) true).map Grid.toRows)
def box27686_24_gram425_right : Option (Grid 12) := box27686_24_gram425_rightRows.map Grid.ofRows
theorem box27686_24_gram425_right_eq : splitChild? row27686Orientation.signs box27686_24_gram425_run0 0 0 1 10 (94769787918475) true = box27686_24_gram425_right := by decide +kernel

theorem box27686_24_gram453_run : box27686_24_gram281_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram281_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram281_right

def box27686_24_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram281_right 0 0 3 7 (-28022941223190) false).map Grid.toRows)
def box27686_24_gram453_left : Option (Grid 12) := box27686_24_gram453_leftRows.map Grid.ofRows
theorem box27686_24_gram453_left_eq : splitChild? row27686Orientation.signs box27686_24_gram281_right 0 0 3 7 (-28022941223190) false = box27686_24_gram453_left := by decide +kernel

def box27686_24_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram281_right 0 0 3 7 (-28022941223190) true).map Grid.toRows)
def box27686_24_gram453_right : Option (Grid 12) := box27686_24_gram453_rightRows.map Grid.ofRows
theorem box27686_24_gram453_right_eq : splitChild? row27686Orientation.signs box27686_24_gram281_right 0 0 3 7 (-28022941223190) true = box27686_24_gram453_right := by decide +kernel

def box27686_24_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram453_left.bind (run row27686Orientation.signs 2 0x75a371a3))).map Grid.toRows)
def box27686_24_gram454_run0 : Option (Grid 12) := box27686_24_gram454_run0Rows.map Grid.ofRows
theorem box27686_24_gram454_run0_eq : (box27686_24_gram453_left.bind (run row27686Orientation.signs 2 0x75a371a3)) = box27686_24_gram454_run0 := by decide +kernel

theorem box27686_24_gram454_run : box27686_24_gram453_left.bind (run row27686Orientation.signs 2 0x75a371a3) = box27686_24_gram454_run0 :=
  box27686_24_gram454_run0_eq

def box27686_24_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram454_run0 0 0 1 10 (158774744957057) false).map Grid.toRows)
def box27686_24_gram454_left : Option (Grid 12) := box27686_24_gram454_leftRows.map Grid.ofRows
theorem box27686_24_gram454_left_eq : splitChild? row27686Orientation.signs box27686_24_gram454_run0 0 0 1 10 (158774744957057) false = box27686_24_gram454_left := by decide +kernel

def box27686_24_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram454_run0 0 0 1 10 (158774744957057) true).map Grid.toRows)
def box27686_24_gram454_right : Option (Grid 12) := box27686_24_gram454_rightRows.map Grid.ofRows
theorem box27686_24_gram454_right_eq : splitChild? row27686Orientation.signs box27686_24_gram454_run0 0 0 1 10 (158774744957057) true = box27686_24_gram454_right := by decide +kernel

theorem box27686_24_gram455_run : box27686_24_gram454_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram454_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram454_left

def box27686_24_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram454_left 0 0 1 7 (-78654612510648) false).map Grid.toRows)
def box27686_24_gram455_left : Option (Grid 12) := box27686_24_gram455_leftRows.map Grid.ofRows
theorem box27686_24_gram455_left_eq : splitChild? row27686Orientation.signs box27686_24_gram454_left 0 0 1 7 (-78654612510648) false = box27686_24_gram455_left := by decide +kernel

def box27686_24_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram454_left 0 0 1 7 (-78654612510648) true).map Grid.toRows)
def box27686_24_gram455_right : Option (Grid 12) := box27686_24_gram455_rightRows.map Grid.ofRows
theorem box27686_24_gram455_right_eq : splitChild? row27686Orientation.signs box27686_24_gram454_left 0 0 1 7 (-78654612510648) true = box27686_24_gram455_right := by decide +kernel

theorem box27686_24_gram497_run : box27686_24_gram453_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram453_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram453_right

def box27686_24_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram453_right 0 0 1 7 (-72042579107137) false).map Grid.toRows)
def box27686_24_gram497_left : Option (Grid 12) := box27686_24_gram497_leftRows.map Grid.ofRows
theorem box27686_24_gram497_left_eq : splitChild? row27686Orientation.signs box27686_24_gram453_right 0 0 1 7 (-72042579107137) false = box27686_24_gram497_left := by decide +kernel

def box27686_24_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram453_right 0 0 1 7 (-72042579107137) true).map Grid.toRows)
def box27686_24_gram497_right : Option (Grid 12) := box27686_24_gram497_rightRows.map Grid.ofRows
theorem box27686_24_gram497_right_eq : splitChild? row27686Orientation.signs box27686_24_gram453_right 0 0 1 7 (-72042579107137) true = box27686_24_gram497_right := by decide +kernel

theorem box27686_24_gram498_run : box27686_24_gram497_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram497_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram497_left

def box27686_24_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram497_left 0 0 1 10 (162951414352494) false).map Grid.toRows)
def box27686_24_gram498_left : Option (Grid 12) := box27686_24_gram498_leftRows.map Grid.ofRows
theorem box27686_24_gram498_left_eq : splitChild? row27686Orientation.signs box27686_24_gram497_left 0 0 1 10 (162951414352494) false = box27686_24_gram498_left := by decide +kernel

def box27686_24_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram497_left 0 0 1 10 (162951414352494) true).map Grid.toRows)
def box27686_24_gram498_right : Option (Grid 12) := box27686_24_gram498_rightRows.map Grid.ofRows
theorem box27686_24_gram498_right_eq : splitChild? row27686Orientation.signs box27686_24_gram497_left 0 0 1 10 (162951414352494) true = box27686_24_gram498_right := by decide +kernel

def box27686_24_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram498_left.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
def box27686_24_gram499_run0 : Option (Grid 12) := box27686_24_gram499_run0Rows.map Grid.ofRows
theorem box27686_24_gram499_run0_eq : (box27686_24_gram498_left.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_24_gram499_run0 := by decide +kernel

theorem box27686_24_gram499_run : box27686_24_gram498_left.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_24_gram499_run0 :=
  box27686_24_gram499_run0_eq

def box27686_24_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram499_run0 0 0 3 7 (-4380063903354) false).map Grid.toRows)
def box27686_24_gram499_left : Option (Grid 12) := box27686_24_gram499_leftRows.map Grid.ofRows
theorem box27686_24_gram499_left_eq : splitChild? row27686Orientation.signs box27686_24_gram499_run0 0 0 3 7 (-4380063903354) false = box27686_24_gram499_left := by decide +kernel

def box27686_24_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram499_run0 0 0 3 7 (-4380063903354) true).map Grid.toRows)
def box27686_24_gram499_right : Option (Grid 12) := box27686_24_gram499_rightRows.map Grid.ofRows
theorem box27686_24_gram499_right_eq : splitChild? row27686Orientation.signs box27686_24_gram499_run0 0 0 3 7 (-4380063903354) true = box27686_24_gram499_right := by decide +kernel

def box27686_24_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram499_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
def box27686_24_gram500_run0 : Option (Grid 12) := box27686_24_gram500_run0Rows.map Grid.ofRows
theorem box27686_24_gram500_run0_eq : (box27686_24_gram499_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_24_gram500_run0 := by decide +kernel

theorem box27686_24_gram500_run : box27686_24_gram499_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_24_gram500_run0 :=
  box27686_24_gram500_run0_eq

def box27686_24_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram500_run0 0 0 1 7 (-94769787918477) false).map Grid.toRows)
def box27686_24_gram500_left : Option (Grid 12) := box27686_24_gram500_leftRows.map Grid.ofRows
theorem box27686_24_gram500_left_eq : splitChild? row27686Orientation.signs box27686_24_gram500_run0 0 0 1 7 (-94769787918477) false = box27686_24_gram500_left := by decide +kernel

def box27686_24_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram500_run0 0 0 1 7 (-94769787918477) true).map Grid.toRows)
def box27686_24_gram500_right : Option (Grid 12) := box27686_24_gram500_rightRows.map Grid.ofRows
theorem box27686_24_gram500_right_eq : splitChild? row27686Orientation.signs box27686_24_gram500_run0 0 0 1 7 (-94769787918477) true = box27686_24_gram500_right := by decide +kernel

def box27686_24_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram500_left.bind (run row27686Orientation.signs 7 0x9230a941953132709143a4714371))).map Grid.toRows)
def box27686_24_gram501_run0 : Option (Grid 12) := box27686_24_gram501_run0Rows.map Grid.ofRows
theorem box27686_24_gram501_run0_eq : (box27686_24_gram500_left.bind (run row27686Orientation.signs 7 0x9230a941953132709143a4714371)) = box27686_24_gram501_run0 := by decide +kernel

theorem box27686_24_gram501_run : box27686_24_gram500_left.bind (run row27686Orientation.signs 7 0x9230a941953132709143a4714371) = box27686_24_gram501_run0 :=
  box27686_24_gram501_run0_eq

def box27686_24_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram501_run0 0 0 1 10 (140224205541154) false).map Grid.toRows)
def box27686_24_gram501_left : Option (Grid 12) := box27686_24_gram501_leftRows.map Grid.ofRows
theorem box27686_24_gram501_left_eq : splitChild? row27686Orientation.signs box27686_24_gram501_run0 0 0 1 10 (140224205541154) false = box27686_24_gram501_left := by decide +kernel

def box27686_24_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram501_run0 0 0 1 10 (140224205541154) true).map Grid.toRows)
def box27686_24_gram501_right : Option (Grid 12) := box27686_24_gram501_rightRows.map Grid.ofRows
theorem box27686_24_gram501_right_eq : splitChild? row27686Orientation.signs box27686_24_gram501_run0 0 0 1 10 (140224205541154) true = box27686_24_gram501_right := by decide +kernel

theorem box27686_24_gram527_run : box27686_24_gram501_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram501_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram501_right

def box27686_24_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram501_right 0 0 3 7 (-16201502563272) false).map Grid.toRows)
def box27686_24_gram527_left : Option (Grid 12) := box27686_24_gram527_leftRows.map Grid.ofRows
theorem box27686_24_gram527_left_eq : splitChild? row27686Orientation.signs box27686_24_gram501_right 0 0 3 7 (-16201502563272) false = box27686_24_gram527_left := by decide +kernel

def box27686_24_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram501_right 0 0 3 7 (-16201502563272) true).map Grid.toRows)
def box27686_24_gram527_right : Option (Grid 12) := box27686_24_gram527_rightRows.map Grid.ofRows
theorem box27686_24_gram527_right_eq : splitChild? row27686Orientation.signs box27686_24_gram501_right 0 0 3 7 (-16201502563272) true = box27686_24_gram527_right := by decide +kernel

def box27686_24_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram500_right.bind (run row27686Orientation.signs 7 0x9230a941954132704375a4715471))).map Grid.toRows)
def box27686_24_gram560_run0 : Option (Grid 12) := box27686_24_gram560_run0Rows.map Grid.ofRows
theorem box27686_24_gram560_run0_eq : (box27686_24_gram500_right.bind (run row27686Orientation.signs 7 0x9230a941954132704375a4715471)) = box27686_24_gram560_run0 := by decide +kernel

theorem box27686_24_gram560_run : box27686_24_gram500_right.bind (run row27686Orientation.signs 7 0x9230a941954132704375a4715471) = box27686_24_gram560_run0 :=
  box27686_24_gram560_run0_eq

def box27686_24_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram560_run0 0 0 1 10 (140224205541154) false).map Grid.toRows)
def box27686_24_gram560_left : Option (Grid 12) := box27686_24_gram560_leftRows.map Grid.ofRows
theorem box27686_24_gram560_left_eq : splitChild? row27686Orientation.signs box27686_24_gram560_run0 0 0 1 10 (140224205541154) false = box27686_24_gram560_left := by decide +kernel

def box27686_24_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram560_run0 0 0 1 10 (140224205541154) true).map Grid.toRows)
def box27686_24_gram560_right : Option (Grid 12) := box27686_24_gram560_rightRows.map Grid.ofRows
theorem box27686_24_gram560_right_eq : splitChild? row27686Orientation.signs box27686_24_gram560_run0 0 0 1 10 (140224205541154) true = box27686_24_gram560_right := by decide +kernel

def box27686_24_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram560_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_24_gram561_run0 : Option (Grid 12) := box27686_24_gram561_run0Rows.map Grid.ofRows
theorem box27686_24_gram561_run0_eq : (box27686_24_gram560_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_24_gram561_run0 := by decide +kernel

theorem box27686_24_gram561_run : box27686_24_gram560_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_24_gram561_run0 :=
  box27686_24_gram561_run0_eq

def box27686_24_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram561_run0 0 0 3 7 (-16201502563272) false).map Grid.toRows)
def box27686_24_gram561_left : Option (Grid 12) := box27686_24_gram561_leftRows.map Grid.ofRows
theorem box27686_24_gram561_left_eq : splitChild? row27686Orientation.signs box27686_24_gram561_run0 0 0 3 7 (-16201502563272) false = box27686_24_gram561_left := by decide +kernel

def box27686_24_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram561_run0 0 0 3 7 (-16201502563272) true).map Grid.toRows)
def box27686_24_gram561_right : Option (Grid 12) := box27686_24_gram561_rightRows.map Grid.ofRows
theorem box27686_24_gram561_right_eq : splitChild? row27686Orientation.signs box27686_24_gram561_run0 0 0 3 7 (-16201502563272) true = box27686_24_gram561_right := by decide +kernel

theorem box27686_24_gram625_run : box27686_24_gram499_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram499_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram499_right

def box27686_24_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram499_right 0 0 1 7 (-94769787918477) false).map Grid.toRows)
def box27686_24_gram625_left : Option (Grid 12) := box27686_24_gram625_leftRows.map Grid.ofRows
theorem box27686_24_gram625_left_eq : splitChild? row27686Orientation.signs box27686_24_gram499_right 0 0 1 7 (-94769787918477) false = box27686_24_gram625_left := by decide +kernel

def box27686_24_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram499_right 0 0 1 7 (-94769787918477) true).map Grid.toRows)
def box27686_24_gram625_right : Option (Grid 12) := box27686_24_gram625_rightRows.map Grid.ofRows
theorem box27686_24_gram625_right_eq : splitChild? row27686Orientation.signs box27686_24_gram499_right 0 0 1 7 (-94769787918477) true = box27686_24_gram625_right := by decide +kernel

def box27686_24_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram625_left.bind (run row27686Orientation.signs 6 0x9230954132704375a4715471))).map Grid.toRows)
def box27686_24_gram626_run0 : Option (Grid 12) := box27686_24_gram626_run0Rows.map Grid.ofRows
theorem box27686_24_gram626_run0_eq : (box27686_24_gram625_left.bind (run row27686Orientation.signs 6 0x9230954132704375a4715471)) = box27686_24_gram626_run0 := by decide +kernel

theorem box27686_24_gram626_run : box27686_24_gram625_left.bind (run row27686Orientation.signs 6 0x9230954132704375a4715471) = box27686_24_gram626_run0 :=
  box27686_24_gram626_run0_eq

def box27686_24_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram626_run0 0 0 1 10 (140224205541154) false).map Grid.toRows)
def box27686_24_gram626_left : Option (Grid 12) := box27686_24_gram626_leftRows.map Grid.ofRows
theorem box27686_24_gram626_left_eq : splitChild? row27686Orientation.signs box27686_24_gram626_run0 0 0 1 10 (140224205541154) false = box27686_24_gram626_left := by decide +kernel

def box27686_24_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram626_run0 0 0 1 10 (140224205541154) true).map Grid.toRows)
def box27686_24_gram626_right : Option (Grid 12) := box27686_24_gram626_rightRows.map Grid.ofRows
theorem box27686_24_gram626_right_eq : splitChild? row27686Orientation.signs box27686_24_gram626_run0 0 0 1 10 (140224205541154) true = box27686_24_gram626_right := by decide +kernel

def box27686_24_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram626_right.bind (run row27686Orientation.signs 1 0xa941))).map Grid.toRows)
def box27686_24_gram644_run0 : Option (Grid 12) := box27686_24_gram644_run0Rows.map Grid.ofRows
theorem box27686_24_gram644_run0_eq : (box27686_24_gram626_right.bind (run row27686Orientation.signs 1 0xa941)) = box27686_24_gram644_run0 := by decide +kernel

theorem box27686_24_gram644_run : box27686_24_gram626_right.bind (run row27686Orientation.signs 1 0xa941) = box27686_24_gram644_run0 :=
  box27686_24_gram644_run0_eq

def box27686_24_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram644_run0 0 0 3 7 (7441374756564) false).map Grid.toRows)
def box27686_24_gram644_left : Option (Grid 12) := box27686_24_gram644_leftRows.map Grid.ofRows
theorem box27686_24_gram644_left_eq : splitChild? row27686Orientation.signs box27686_24_gram644_run0 0 0 3 7 (7441374756564) false = box27686_24_gram644_left := by decide +kernel

def box27686_24_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram644_run0 0 0 3 7 (7441374756564) true).map Grid.toRows)
def box27686_24_gram644_right : Option (Grid 12) := box27686_24_gram644_rightRows.map Grid.ofRows
theorem box27686_24_gram644_right_eq : splitChild? row27686Orientation.signs box27686_24_gram644_run0 0 0 3 7 (7441374756564) true = box27686_24_gram644_right := by decide +kernel

def box27686_24_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram625_right.bind (run row27686Orientation.signs 7 0x923095413270437575a1a4715471))).map Grid.toRows)
def box27686_24_gram681_run0 : Option (Grid 12) := box27686_24_gram681_run0Rows.map Grid.ofRows
theorem box27686_24_gram681_run0_eq : (box27686_24_gram625_right.bind (run row27686Orientation.signs 7 0x923095413270437575a1a4715471)) = box27686_24_gram681_run0 := by decide +kernel

theorem box27686_24_gram681_run : box27686_24_gram625_right.bind (run row27686Orientation.signs 7 0x923095413270437575a1a4715471) = box27686_24_gram681_run0 :=
  box27686_24_gram681_run0_eq

def box27686_24_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram681_run0 0 0 1 10 (140224205541154) false).map Grid.toRows)
def box27686_24_gram681_left : Option (Grid 12) := box27686_24_gram681_leftRows.map Grid.ofRows
theorem box27686_24_gram681_left_eq : splitChild? row27686Orientation.signs box27686_24_gram681_run0 0 0 1 10 (140224205541154) false = box27686_24_gram681_left := by decide +kernel

def box27686_24_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram681_run0 0 0 1 10 (140224205541154) true).map Grid.toRows)
def box27686_24_gram681_right : Option (Grid 12) := box27686_24_gram681_rightRows.map Grid.ofRows
theorem box27686_24_gram681_right_eq : splitChild? row27686Orientation.signs box27686_24_gram681_run0 0 0 1 10 (140224205541154) true = box27686_24_gram681_right := by decide +kernel

def box27686_24_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram681_left.bind (run row27686Orientation.signs 1 0xa941))).map Grid.toRows)
def box27686_24_gram682_run0 : Option (Grid 12) := box27686_24_gram682_run0Rows.map Grid.ofRows
theorem box27686_24_gram682_run0_eq : (box27686_24_gram681_left.bind (run row27686Orientation.signs 1 0xa941)) = box27686_24_gram682_run0 := by decide +kernel

theorem box27686_24_gram682_run : box27686_24_gram681_left.bind (run row27686Orientation.signs 1 0xa941) = box27686_24_gram682_run0 :=
  box27686_24_gram682_run0_eq

def box27686_24_gram682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram682_run0 0 0 3 7 (7441374756564) false).map Grid.toRows)
def box27686_24_gram682_left : Option (Grid 12) := box27686_24_gram682_leftRows.map Grid.ofRows
theorem box27686_24_gram682_left_eq : splitChild? row27686Orientation.signs box27686_24_gram682_run0 0 0 3 7 (7441374756564) false = box27686_24_gram682_left := by decide +kernel

def box27686_24_gram682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram682_run0 0 0 3 7 (7441374756564) true).map Grid.toRows)
def box27686_24_gram682_right : Option (Grid 12) := box27686_24_gram682_rightRows.map Grid.ofRows
theorem box27686_24_gram682_right_eq : splitChild? row27686Orientation.signs box27686_24_gram682_run0 0 0 3 7 (7441374756564) true = box27686_24_gram682_right := by decide +kernel

def box27686_24_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram681_right.bind (run row27686Orientation.signs 3 0x87a175a1a931))).map Grid.toRows)
def box27686_24_gram715_run0 : Option (Grid 12) := box27686_24_gram715_run0Rows.map Grid.ofRows
theorem box27686_24_gram715_run0_eq : (box27686_24_gram681_right.bind (run row27686Orientation.signs 3 0x87a175a1a931)) = box27686_24_gram715_run0 := by decide +kernel

theorem box27686_24_gram715_run : box27686_24_gram681_right.bind (run row27686Orientation.signs 3 0x87a175a1a931) = box27686_24_gram715_run0 :=
  box27686_24_gram715_run0_eq

def box27686_24_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram715_run0 0 0 3 7 (7441374756564) false).map Grid.toRows)
def box27686_24_gram715_left : Option (Grid 12) := box27686_24_gram715_leftRows.map Grid.ofRows
theorem box27686_24_gram715_left_eq : splitChild? row27686Orientation.signs box27686_24_gram715_run0 0 0 3 7 (7441374756564) false = box27686_24_gram715_left := by decide +kernel

def box27686_24_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram715_run0 0 0 3 7 (7441374756564) true).map Grid.toRows)
def box27686_24_gram715_right : Option (Grid 12) := box27686_24_gram715_rightRows.map Grid.ofRows
theorem box27686_24_gram715_right_eq : splitChild? row27686Orientation.signs box27686_24_gram715_run0 0 0 3 7 (7441374756564) true = box27686_24_gram715_right := by decide +kernel

def box27686_24_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram497_right.bind (run row27686Orientation.signs 5 0x213032707032a1737031))).map Grid.toRows)
def box27686_24_gram757_run0 : Option (Grid 12) := box27686_24_gram757_run0Rows.map Grid.ofRows
theorem box27686_24_gram757_run0_eq : (box27686_24_gram497_right.bind (run row27686Orientation.signs 5 0x213032707032a1737031)) = box27686_24_gram757_run0 := by decide +kernel

theorem box27686_24_gram757_run : box27686_24_gram497_right.bind (run row27686Orientation.signs 5 0x213032707032a1737031) = box27686_24_gram757_run0 :=
  box27686_24_gram757_run0_eq

def box27686_24_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram757_run0 0 0 1 10 (146835965597324) false).map Grid.toRows)
def box27686_24_gram757_left : Option (Grid 12) := box27686_24_gram757_leftRows.map Grid.ofRows
theorem box27686_24_gram757_left_eq : splitChild? row27686Orientation.signs box27686_24_gram757_run0 0 0 1 10 (146835965597324) false = box27686_24_gram757_left := by decide +kernel

def box27686_24_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram757_run0 0 0 1 10 (146835965597324) true).map Grid.toRows)
def box27686_24_gram757_right : Option (Grid 12) := box27686_24_gram757_rightRows.map Grid.ofRows
theorem box27686_24_gram757_right_eq : splitChild? row27686Orientation.signs box27686_24_gram757_run0 0 0 1 10 (146835965597324) true = box27686_24_gram757_right := by decide +kernel

theorem box27686_24_gram758_run : box27686_24_gram757_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram757_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram757_left

def box27686_24_gram758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram757_left 0 0 3 7 (-4380063903354) false).map Grid.toRows)
def box27686_24_gram758_left : Option (Grid 12) := box27686_24_gram758_leftRows.map Grid.ofRows
theorem box27686_24_gram758_left_eq : splitChild? row27686Orientation.signs box27686_24_gram757_left 0 0 3 7 (-4380063903354) false = box27686_24_gram758_left := by decide +kernel

def box27686_24_gram758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram757_left 0 0 3 7 (-4380063903354) true).map Grid.toRows)
def box27686_24_gram758_right : Option (Grid 12) := box27686_24_gram758_rightRows.map Grid.ofRows
theorem box27686_24_gram758_right_eq : splitChild? row27686Orientation.signs box27686_24_gram757_left 0 0 3 7 (-4380063903354) true = box27686_24_gram758_right := by decide +kernel

def box27686_24_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram758_left.bind (run row27686Orientation.signs 32 0x43a7213063205273605275a1a4715471a37153715031321052732173713275a15371213032102173713275a121303210217321303210217371322130321021732130321021732130321075a321733270))).map Grid.toRows)
def box27686_24_gram759_run0 : Option (Grid 12) := box27686_24_gram759_run0Rows.map Grid.ofRows
theorem box27686_24_gram759_run0_eq : (box27686_24_gram758_left.bind (run row27686Orientation.signs 32 0x43a7213063205273605275a1a4715471a37153715031321052732173713275a15371213032102173713275a121303210217321303210217371322130321021732130321021732130321075a321733270)) = box27686_24_gram759_run0 := by decide +kernel

def box27686_24_gram759_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram759_run0.bind (run row27686Orientation.signs 8 0x43a7213063205273605275a1a4715471))).map Grid.toRows)
def box27686_24_gram759_run32 : Option (Grid 12) := box27686_24_gram759_run32Rows.map Grid.ofRows
theorem box27686_24_gram759_run32_eq : (box27686_24_gram759_run0.bind (run row27686Orientation.signs 8 0x43a7213063205273605275a1a4715471)) = box27686_24_gram759_run32 := by decide +kernel

theorem box27686_24_gram759_run : box27686_24_gram758_left.bind (run row27686Orientation.signs 40 0x43a7213063205273605275a1a4715471a37153715031321052732173713275a15371213032102173713275a121303210217321303210217371322130321021732130321021732130321075a321733270) = box27686_24_gram759_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x43a7213063205273605275a1a4715471a37153715031321052732173713275a15371213032102173713275a121303210217321303210217371322130321021732130321021732130321075a321733270 box27686_24_gram759_run0_eq (box27686_24_gram759_run32_eq)

def box27686_24_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram759_run32 0 0 1 7 (-57106997728108) false).map Grid.toRows)
def box27686_24_gram759_left : Option (Grid 12) := box27686_24_gram759_leftRows.map Grid.ofRows
theorem box27686_24_gram759_left_eq : splitChild? row27686Orientation.signs box27686_24_gram759_run32 0 0 1 7 (-57106997728108) false = box27686_24_gram759_left := by decide +kernel

def box27686_24_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram759_run32 0 0 1 7 (-57106997728108) true).map Grid.toRows)
def box27686_24_gram759_right : Option (Grid 12) := box27686_24_gram759_rightRows.map Grid.ofRows
theorem box27686_24_gram759_right_eq : splitChild? row27686Orientation.signs box27686_24_gram759_run32 0 0 1 7 (-57106997728108) true = box27686_24_gram759_right := by decide +kernel

theorem box27686_24_gram776_run : box27686_24_gram758_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram758_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram758_right

def box27686_24_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram758_right 0 0 1 7 (-49315370295798) false).map Grid.toRows)
def box27686_24_gram776_left : Option (Grid 12) := box27686_24_gram776_leftRows.map Grid.ofRows
theorem box27686_24_gram776_left_eq : splitChild? row27686Orientation.signs box27686_24_gram758_right 0 0 1 7 (-49315370295798) false = box27686_24_gram776_left := by decide +kernel

def box27686_24_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram758_right 0 0 1 7 (-49315370295798) true).map Grid.toRows)
def box27686_24_gram776_right : Option (Grid 12) := box27686_24_gram776_rightRows.map Grid.ofRows
theorem box27686_24_gram776_right_eq : splitChild? row27686Orientation.signs box27686_24_gram758_right 0 0 1 7 (-49315370295798) true = box27686_24_gram776_right := by decide +kernel

def box27686_24_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram776_left.bind (run row27686Orientation.signs 17 0x321021736372213032102173213032102173213032102173a93143a7a471a3719230))).map Grid.toRows)
def box27686_24_gram777_run0 : Option (Grid 12) := box27686_24_gram777_run0Rows.map Grid.ofRows
theorem box27686_24_gram777_run0_eq : (box27686_24_gram776_left.bind (run row27686Orientation.signs 17 0x321021736372213032102173213032102173213032102173a93143a7a471a3719230)) = box27686_24_gram777_run0 := by decide +kernel

theorem box27686_24_gram777_run : box27686_24_gram776_left.bind (run row27686Orientation.signs 17 0x321021736372213032102173213032102173213032102173a93143a7a471a3719230) = box27686_24_gram777_run0 :=
  box27686_24_gram777_run0_eq

def box27686_24_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram777_run0 0 0 1 10 (132166481163569) false).map Grid.toRows)
def box27686_24_gram777_left : Option (Grid 12) := box27686_24_gram777_leftRows.map Grid.ofRows
theorem box27686_24_gram777_left_eq : splitChild? row27686Orientation.signs box27686_24_gram777_run0 0 0 1 10 (132166481163569) false = box27686_24_gram777_left := by decide +kernel

def box27686_24_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram777_run0 0 0 1 10 (132166481163569) true).map Grid.toRows)
def box27686_24_gram777_right : Option (Grid 12) := box27686_24_gram777_rightRows.map Grid.ofRows
theorem box27686_24_gram777_right_eq : splitChild? row27686Orientation.signs box27686_24_gram777_run0 0 0 1 10 (132166481163569) true = box27686_24_gram777_right := by decide +kernel

def box27686_24_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram777_left.bind (run row27686Orientation.signs 6 0x6320605250315273537175a1))).map Grid.toRows)
def box27686_24_gram778_run0 : Option (Grid 12) := box27686_24_gram778_run0Rows.map Grid.ofRows
theorem box27686_24_gram778_run0_eq : (box27686_24_gram777_left.bind (run row27686Orientation.signs 6 0x6320605250315273537175a1)) = box27686_24_gram778_run0 := by decide +kernel

theorem box27686_24_gram778_run : box27686_24_gram777_left.bind (run row27686Orientation.signs 6 0x6320605250315273537175a1) = box27686_24_gram778_run0 :=
  box27686_24_gram778_run0_eq

def box27686_24_gram778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram778_run0 0 0 3 7 (7441374756564) false).map Grid.toRows)
def box27686_24_gram778_left : Option (Grid 12) := box27686_24_gram778_leftRows.map Grid.ofRows
theorem box27686_24_gram778_left_eq : splitChild? row27686Orientation.signs box27686_24_gram778_run0 0 0 3 7 (7441374756564) false = box27686_24_gram778_left := by decide +kernel

def box27686_24_gram778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram778_run0 0 0 3 7 (7441374756564) true).map Grid.toRows)
def box27686_24_gram778_right : Option (Grid 12) := box27686_24_gram778_rightRows.map Grid.ofRows
theorem box27686_24_gram778_right_eq : splitChild? row27686Orientation.signs box27686_24_gram778_run0 0 0 3 7 (7441374756564) true = box27686_24_gram778_right := by decide +kernel

def box27686_24_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram777_right.bind (run row27686Orientation.signs 6 0x61525273537187a175a1a471))).map Grid.toRows)
def box27686_24_gram797_run0 : Option (Grid 12) := box27686_24_gram797_run0Rows.map Grid.ofRows
theorem box27686_24_gram797_run0_eq : (box27686_24_gram777_right.bind (run row27686Orientation.signs 6 0x61525273537187a175a1a471)) = box27686_24_gram797_run0 := by decide +kernel

theorem box27686_24_gram797_run : box27686_24_gram777_right.bind (run row27686Orientation.signs 6 0x61525273537187a175a1a471) = box27686_24_gram797_run0 :=
  box27686_24_gram797_run0_eq

def box27686_24_gram797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram797_run0 0 0 3 7 (7441374756564) false).map Grid.toRows)
def box27686_24_gram797_left : Option (Grid 12) := box27686_24_gram797_leftRows.map Grid.ofRows
theorem box27686_24_gram797_left_eq : splitChild? row27686Orientation.signs box27686_24_gram797_run0 0 0 3 7 (7441374756564) false = box27686_24_gram797_left := by decide +kernel

def box27686_24_gram797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram797_run0 0 0 3 7 (7441374756564) true).map Grid.toRows)
def box27686_24_gram797_right : Option (Grid 12) := box27686_24_gram797_rightRows.map Grid.ofRows
theorem box27686_24_gram797_right_eq : splitChild? row27686Orientation.signs box27686_24_gram797_run0 0 0 3 7 (7441374756564) true = box27686_24_gram797_right := by decide +kernel

theorem box27686_24_gram805_run : box27686_24_gram797_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram797_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram797_right

def box27686_24_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram797_right 0 0 1 7 (-60678974701468) false).map Grid.toRows)
def box27686_24_gram805_left : Option (Grid 12) := box27686_24_gram805_leftRows.map Grid.ofRows
theorem box27686_24_gram805_left_eq : splitChild? row27686Orientation.signs box27686_24_gram797_right 0 0 1 7 (-60678974701468) false = box27686_24_gram805_left := by decide +kernel

def box27686_24_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram797_right 0 0 1 7 (-60678974701468) true).map Grid.toRows)
def box27686_24_gram805_right : Option (Grid 12) := box27686_24_gram805_rightRows.map Grid.ofRows
theorem box27686_24_gram805_right_eq : splitChild? row27686Orientation.signs box27686_24_gram797_right 0 0 1 7 (-60678974701468) true = box27686_24_gram805_right := by decide +kernel

theorem box27686_24_gram834_run : box27686_24_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram0_right

def box27686_24_gram834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram0_right 0 0 3 7 (113834322695828) false).map Grid.toRows)
def box27686_24_gram834_left : Option (Grid 12) := box27686_24_gram834_leftRows.map Grid.ofRows
theorem box27686_24_gram834_left_eq : splitChild? row27686Orientation.signs box27686_24_gram0_right 0 0 3 7 (113834322695828) false = box27686_24_gram834_left := by decide +kernel

def box27686_24_gram834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram0_right 0 0 3 7 (113834322695828) true).map Grid.toRows)
def box27686_24_gram834_right : Option (Grid 12) := box27686_24_gram834_rightRows.map Grid.ofRows
theorem box27686_24_gram834_right_eq : splitChild? row27686Orientation.signs box27686_24_gram0_right 0 0 3 7 (113834322695828) true = box27686_24_gram834_right := by decide +kernel

theorem box27686_24_gram835_run : box27686_24_gram834_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram834_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram834_left

def box27686_24_gram835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram834_left 0 0 1 7 (-117496996729816) false).map Grid.toRows)
def box27686_24_gram835_left : Option (Grid 12) := box27686_24_gram835_leftRows.map Grid.ofRows
theorem box27686_24_gram835_left_eq : splitChild? row27686Orientation.signs box27686_24_gram834_left 0 0 1 7 (-117496996729816) false = box27686_24_gram835_left := by decide +kernel

def box27686_24_gram835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram834_left 0 0 1 7 (-117496996729816) true).map Grid.toRows)
def box27686_24_gram835_right : Option (Grid 12) := box27686_24_gram835_rightRows.map Grid.ofRows
theorem box27686_24_gram835_right_eq : splitChild? row27686Orientation.signs box27686_24_gram834_left 0 0 1 7 (-117496996729816) true = box27686_24_gram835_right := by decide +kernel

theorem box27686_24_gram889_run : box27686_24_gram835_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram835_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram835_right

def box27686_24_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram835_right 0 0 1 10 (117496996729815) false).map Grid.toRows)
def box27686_24_gram889_left : Option (Grid 12) := box27686_24_gram889_leftRows.map Grid.ofRows
theorem box27686_24_gram889_left_eq : splitChild? row27686Orientation.signs box27686_24_gram835_right 0 0 1 10 (117496996729815) false = box27686_24_gram889_left := by decide +kernel

def box27686_24_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram835_right 0 0 1 10 (117496996729815) true).map Grid.toRows)
def box27686_24_gram889_right : Option (Grid 12) := box27686_24_gram889_rightRows.map Grid.ofRows
theorem box27686_24_gram889_right_eq : splitChild? row27686Orientation.signs box27686_24_gram835_right 0 0 1 10 (117496996729815) true = box27686_24_gram889_right := by decide +kernel

theorem box27686_24_gram890_run : box27686_24_gram889_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram889_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram889_left

def box27686_24_gram890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram889_left 0 0 3 7 (66548568056155) false).map Grid.toRows)
def box27686_24_gram890_left : Option (Grid 12) := box27686_24_gram890_leftRows.map Grid.ofRows
theorem box27686_24_gram890_left_eq : splitChild? row27686Orientation.signs box27686_24_gram889_left 0 0 3 7 (66548568056155) false = box27686_24_gram890_left := by decide +kernel

def box27686_24_gram890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram889_left 0 0 3 7 (66548568056155) true).map Grid.toRows)
def box27686_24_gram890_right : Option (Grid 12) := box27686_24_gram890_rightRows.map Grid.ofRows
theorem box27686_24_gram890_right_eq : splitChild? row27686Orientation.signs box27686_24_gram889_left 0 0 3 7 (66548568056155) true = box27686_24_gram890_right := by decide +kernel

theorem box27686_24_gram891_run : box27686_24_gram890_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram890_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram890_left

def box27686_24_gram891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram890_left 0 0 1 7 (-72042579107137) false).map Grid.toRows)
def box27686_24_gram891_left : Option (Grid 12) := box27686_24_gram891_leftRows.map Grid.ofRows
theorem box27686_24_gram891_left_eq : splitChild? row27686Orientation.signs box27686_24_gram890_left 0 0 1 7 (-72042579107137) false = box27686_24_gram891_left := by decide +kernel

def box27686_24_gram891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram890_left 0 0 1 7 (-72042579107137) true).map Grid.toRows)
def box27686_24_gram891_right : Option (Grid 12) := box27686_24_gram891_rightRows.map Grid.ofRows
theorem box27686_24_gram891_right_eq : splitChild? row27686Orientation.signs box27686_24_gram890_left 0 0 1 7 (-72042579107137) true = box27686_24_gram891_right := by decide +kernel

theorem box27686_24_gram892_run : box27686_24_gram891_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram891_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram891_left

def box27686_24_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram891_left 0 0 1 10 (72042579107136) false).map Grid.toRows)
def box27686_24_gram892_left : Option (Grid 12) := box27686_24_gram892_leftRows.map Grid.ofRows
theorem box27686_24_gram892_left_eq : splitChild? row27686Orientation.signs box27686_24_gram891_left 0 0 1 10 (72042579107136) false = box27686_24_gram892_left := by decide +kernel

def box27686_24_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram891_left 0 0 1 10 (72042579107136) true).map Grid.toRows)
def box27686_24_gram892_right : Option (Grid 12) := box27686_24_gram892_rightRows.map Grid.ofRows
theorem box27686_24_gram892_right_eq : splitChild? row27686Orientation.signs box27686_24_gram891_left 0 0 1 10 (72042579107136) true = box27686_24_gram892_right := by decide +kernel

theorem box27686_24_gram971_run : box27686_24_gram891_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram891_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram891_right

def box27686_24_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram891_right 0 0 1 10 (72042579107136) false).map Grid.toRows)
def box27686_24_gram971_left : Option (Grid 12) := box27686_24_gram971_leftRows.map Grid.ofRows
theorem box27686_24_gram971_left_eq : splitChild? row27686Orientation.signs box27686_24_gram891_right 0 0 1 10 (72042579107136) false = box27686_24_gram971_left := by decide +kernel

def box27686_24_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram891_right 0 0 1 10 (72042579107136) true).map Grid.toRows)
def box27686_24_gram971_right : Option (Grid 12) := box27686_24_gram971_rightRows.map Grid.ofRows
theorem box27686_24_gram971_right_eq : splitChild? row27686Orientation.signs box27686_24_gram891_right 0 0 1 10 (72042579107136) true = box27686_24_gram971_right := by decide +kernel

theorem box27686_24_gram972_run : box27686_24_gram971_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram971_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram971_left

def box27686_24_gram972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram971_left 0 0 3 7 (42905690736319) false).map Grid.toRows)
def box27686_24_gram972_left : Option (Grid 12) := box27686_24_gram972_leftRows.map Grid.ofRows
theorem box27686_24_gram972_left_eq : splitChild? row27686Orientation.signs box27686_24_gram971_left 0 0 3 7 (42905690736319) false = box27686_24_gram972_left := by decide +kernel

def box27686_24_gram972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram971_left 0 0 3 7 (42905690736319) true).map Grid.toRows)
def box27686_24_gram972_right : Option (Grid 12) := box27686_24_gram972_rightRows.map Grid.ofRows
theorem box27686_24_gram972_right_eq : splitChild? row27686Orientation.signs box27686_24_gram971_left 0 0 3 7 (42905690736319) true = box27686_24_gram972_right := by decide +kernel

theorem box27686_24_gram988_run : box27686_24_gram972_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram972_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram972_right

def box27686_24_gram988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram972_right 0 0 1 7 (-49315370295798) false).map Grid.toRows)
def box27686_24_gram988_left : Option (Grid 12) := box27686_24_gram988_leftRows.map Grid.ofRows
theorem box27686_24_gram988_left_eq : splitChild? row27686Orientation.signs box27686_24_gram972_right 0 0 1 7 (-49315370295798) false = box27686_24_gram988_left := by decide +kernel

def box27686_24_gram988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram972_right 0 0 1 7 (-49315370295798) true).map Grid.toRows)
def box27686_24_gram988_right : Option (Grid 12) := box27686_24_gram988_rightRows.map Grid.ofRows
theorem box27686_24_gram988_right_eq : splitChild? row27686Orientation.signs box27686_24_gram972_right 0 0 1 7 (-49315370295798) true = box27686_24_gram988_right := by decide +kernel

def box27686_24_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram988_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_24_gram992_run0 : Option (Grid 12) := box27686_24_gram992_run0Rows.map Grid.ofRows
theorem box27686_24_gram992_run0_eq : (box27686_24_gram988_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_24_gram992_run0 := by decide +kernel

theorem box27686_24_gram992_run : box27686_24_gram988_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_24_gram992_run0 :=
  box27686_24_gram992_run0_eq

def box27686_24_gram992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram992_run0 0 0 1 10 (49315370295797) false).map Grid.toRows)
def box27686_24_gram992_left : Option (Grid 12) := box27686_24_gram992_leftRows.map Grid.ofRows
theorem box27686_24_gram992_left_eq : splitChild? row27686Orientation.signs box27686_24_gram992_run0 0 0 1 10 (49315370295797) false = box27686_24_gram992_left := by decide +kernel

def box27686_24_gram992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram992_run0 0 0 1 10 (49315370295797) true).map Grid.toRows)
def box27686_24_gram992_right : Option (Grid 12) := box27686_24_gram992_rightRows.map Grid.ofRows
theorem box27686_24_gram992_right_eq : splitChild? row27686Orientation.signs box27686_24_gram992_run0 0 0 1 10 (49315370295797) true = box27686_24_gram992_right := by decide +kernel

theorem box27686_24_gram1013_run : box27686_24_gram971_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram971_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram971_right

def box27686_24_gram1013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram971_right 0 0 3 7 (42905690736319) false).map Grid.toRows)
def box27686_24_gram1013_left : Option (Grid 12) := box27686_24_gram1013_leftRows.map Grid.ofRows
theorem box27686_24_gram1013_left_eq : splitChild? row27686Orientation.signs box27686_24_gram971_right 0 0 3 7 (42905690736319) false = box27686_24_gram1013_left := by decide +kernel

def box27686_24_gram1013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram971_right 0 0 3 7 (42905690736319) true).map Grid.toRows)
def box27686_24_gram1013_right : Option (Grid 12) := box27686_24_gram1013_rightRows.map Grid.ofRows
theorem box27686_24_gram1013_right_eq : splitChild? row27686Orientation.signs box27686_24_gram971_right 0 0 3 7 (42905690736319) true = box27686_24_gram1013_right := by decide +kernel

theorem box27686_24_gram1014_run : box27686_24_gram1013_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1013_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1013_left

def box27686_24_gram1014_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1013_left 0 0 1 7 (-49315370295798) false).map Grid.toRows)
def box27686_24_gram1014_left : Option (Grid 12) := box27686_24_gram1014_leftRows.map Grid.ofRows
theorem box27686_24_gram1014_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1013_left 0 0 1 7 (-49315370295798) false = box27686_24_gram1014_left := by decide +kernel

def box27686_24_gram1014_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1013_left 0 0 1 7 (-49315370295798) true).map Grid.toRows)
def box27686_24_gram1014_right : Option (Grid 12) := box27686_24_gram1014_rightRows.map Grid.ofRows
theorem box27686_24_gram1014_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1013_left 0 0 1 7 (-49315370295798) true = box27686_24_gram1014_right := by decide +kernel

def box27686_24_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1014_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_24_gram1015_run0 : Option (Grid 12) := box27686_24_gram1015_run0Rows.map Grid.ofRows
theorem box27686_24_gram1015_run0_eq : (box27686_24_gram1014_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_24_gram1015_run0 := by decide +kernel

theorem box27686_24_gram1015_run : box27686_24_gram1014_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_24_gram1015_run0 :=
  box27686_24_gram1015_run0_eq

def box27686_24_gram1015_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1015_run0 0 0 1 10 (94769787918475) false).map Grid.toRows)
def box27686_24_gram1015_left : Option (Grid 12) := box27686_24_gram1015_leftRows.map Grid.ofRows
theorem box27686_24_gram1015_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1015_run0 0 0 1 10 (94769787918475) false = box27686_24_gram1015_left := by decide +kernel

def box27686_24_gram1015_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1015_run0 0 0 1 10 (94769787918475) true).map Grid.toRows)
def box27686_24_gram1015_right : Option (Grid 12) := box27686_24_gram1015_rightRows.map Grid.ofRows
theorem box27686_24_gram1015_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1015_run0 0 0 1 10 (94769787918475) true = box27686_24_gram1015_right := by decide +kernel

def box27686_24_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1014_right.bind (run row27686Orientation.signs 9 0x217321303210217332102173321021303210))).map Grid.toRows)
def box27686_24_gram1036_run0 : Option (Grid 12) := box27686_24_gram1036_run0Rows.map Grid.ofRows
theorem box27686_24_gram1036_run0_eq : (box27686_24_gram1014_right.bind (run row27686Orientation.signs 9 0x217321303210217332102173321021303210)) = box27686_24_gram1036_run0 := by decide +kernel

theorem box27686_24_gram1036_run : box27686_24_gram1014_right.bind (run row27686Orientation.signs 9 0x217321303210217332102173321021303210) = box27686_24_gram1036_run0 :=
  box27686_24_gram1036_run0_eq

def box27686_24_gram1036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1036_run0 0 0 1 10 (94769787918475) false).map Grid.toRows)
def box27686_24_gram1036_left : Option (Grid 12) := box27686_24_gram1036_leftRows.map Grid.ofRows
theorem box27686_24_gram1036_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1036_run0 0 0 1 10 (94769787918475) false = box27686_24_gram1036_left := by decide +kernel

def box27686_24_gram1036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1036_run0 0 0 1 10 (94769787918475) true).map Grid.toRows)
def box27686_24_gram1036_right : Option (Grid 12) := box27686_24_gram1036_rightRows.map Grid.ofRows
theorem box27686_24_gram1036_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1036_run0 0 0 1 10 (94769787918475) true = box27686_24_gram1036_right := by decide +kernel

theorem box27686_24_gram1057_run : box27686_24_gram1013_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1013_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1013_right

def box27686_24_gram1057_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1013_right 0 0 1 7 (-49315370295798) false).map Grid.toRows)
def box27686_24_gram1057_left : Option (Grid 12) := box27686_24_gram1057_leftRows.map Grid.ofRows
theorem box27686_24_gram1057_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1013_right 0 0 1 7 (-49315370295798) false = box27686_24_gram1057_left := by decide +kernel

def box27686_24_gram1057_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1013_right 0 0 1 7 (-49315370295798) true).map Grid.toRows)
def box27686_24_gram1057_right : Option (Grid 12) := box27686_24_gram1057_rightRows.map Grid.ofRows
theorem box27686_24_gram1057_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1013_right 0 0 1 7 (-49315370295798) true = box27686_24_gram1057_right := by decide +kernel

def box27686_24_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1057_left.bind (run row27686Orientation.signs 2 0x43717031))).map Grid.toRows)
def box27686_24_gram1058_run0 : Option (Grid 12) := box27686_24_gram1058_run0Rows.map Grid.ofRows
theorem box27686_24_gram1058_run0_eq : (box27686_24_gram1057_left.bind (run row27686Orientation.signs 2 0x43717031)) = box27686_24_gram1058_run0 := by decide +kernel

theorem box27686_24_gram1058_run : box27686_24_gram1057_left.bind (run row27686Orientation.signs 2 0x43717031) = box27686_24_gram1058_run0 :=
  box27686_24_gram1058_run0_eq

def box27686_24_gram1058_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1058_run0 0 0 1 10 (94769787918475) false).map Grid.toRows)
def box27686_24_gram1058_left : Option (Grid 12) := box27686_24_gram1058_leftRows.map Grid.ofRows
theorem box27686_24_gram1058_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1058_run0 0 0 1 10 (94769787918475) false = box27686_24_gram1058_left := by decide +kernel

def box27686_24_gram1058_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1058_run0 0 0 1 10 (94769787918475) true).map Grid.toRows)
def box27686_24_gram1058_right : Option (Grid 12) := box27686_24_gram1058_rightRows.map Grid.ofRows
theorem box27686_24_gram1058_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1058_run0 0 0 1 10 (94769787918475) true = box27686_24_gram1058_right := by decide +kernel

def box27686_24_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1057_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_24_gram1081_run0 : Option (Grid 12) := box27686_24_gram1081_run0Rows.map Grid.ofRows
theorem box27686_24_gram1081_run0_eq : (box27686_24_gram1057_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_24_gram1081_run0 := by decide +kernel

theorem box27686_24_gram1081_run : box27686_24_gram1057_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_24_gram1081_run0 :=
  box27686_24_gram1081_run0_eq

def box27686_24_gram1081_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1081_run0 0 0 1 10 (94769787918475) false).map Grid.toRows)
def box27686_24_gram1081_left : Option (Grid 12) := box27686_24_gram1081_leftRows.map Grid.ofRows
theorem box27686_24_gram1081_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1081_run0 0 0 1 10 (94769787918475) false = box27686_24_gram1081_left := by decide +kernel

def box27686_24_gram1081_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1081_run0 0 0 1 10 (94769787918475) true).map Grid.toRows)
def box27686_24_gram1081_right : Option (Grid 12) := box27686_24_gram1081_rightRows.map Grid.ofRows
theorem box27686_24_gram1081_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1081_run0 0 0 1 10 (94769787918475) true = box27686_24_gram1081_right := by decide +kernel

def box27686_24_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1081_right.bind (run row27686Orientation.signs 2 0x75a12130))).map Grid.toRows)
def box27686_24_gram1099_run0 : Option (Grid 12) := box27686_24_gram1099_run0Rows.map Grid.ofRows
theorem box27686_24_gram1099_run0_eq : (box27686_24_gram1081_right.bind (run row27686Orientation.signs 2 0x75a12130)) = box27686_24_gram1099_run0 := by decide +kernel

theorem box27686_24_gram1099_run : box27686_24_gram1081_right.bind (run row27686Orientation.signs 2 0x75a12130) = box27686_24_gram1099_run0 :=
  box27686_24_gram1099_run0_eq

def box27686_24_gram1099_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1099_run0 0 0 3 7 (54727129396237) false).map Grid.toRows)
def box27686_24_gram1099_left : Option (Grid 12) := box27686_24_gram1099_leftRows.map Grid.ofRows
theorem box27686_24_gram1099_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1099_run0 0 0 3 7 (54727129396237) false = box27686_24_gram1099_left := by decide +kernel

def box27686_24_gram1099_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1099_run0 0 0 3 7 (54727129396237) true).map Grid.toRows)
def box27686_24_gram1099_right : Option (Grid 12) := box27686_24_gram1099_rightRows.map Grid.ofRows
theorem box27686_24_gram1099_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1099_run0 0 0 3 7 (54727129396237) true = box27686_24_gram1099_right := by decide +kernel

theorem box27686_24_gram1122_run : box27686_24_gram890_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram890_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram890_right

def box27686_24_gram1122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram890_right 0 0 1 7 (-72042579107137) false).map Grid.toRows)
def box27686_24_gram1122_left : Option (Grid 12) := box27686_24_gram1122_leftRows.map Grid.ofRows
theorem box27686_24_gram1122_left_eq : splitChild? row27686Orientation.signs box27686_24_gram890_right 0 0 1 7 (-72042579107137) false = box27686_24_gram1122_left := by decide +kernel

def box27686_24_gram1122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram890_right 0 0 1 7 (-72042579107137) true).map Grid.toRows)
def box27686_24_gram1122_right : Option (Grid 12) := box27686_24_gram1122_rightRows.map Grid.ofRows
theorem box27686_24_gram1122_right_eq : splitChild? row27686Orientation.signs box27686_24_gram890_right 0 0 1 7 (-72042579107137) true = box27686_24_gram1122_right := by decide +kernel

theorem box27686_24_gram1170_run : box27686_24_gram1122_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1122_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1122_right

def box27686_24_gram1170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1122_right 0 0 1 10 (72042579107136) false).map Grid.toRows)
def box27686_24_gram1170_left : Option (Grid 12) := box27686_24_gram1170_leftRows.map Grid.ofRows
theorem box27686_24_gram1170_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1122_right 0 0 1 10 (72042579107136) false = box27686_24_gram1170_left := by decide +kernel

def box27686_24_gram1170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1122_right 0 0 1 10 (72042579107136) true).map Grid.toRows)
def box27686_24_gram1170_right : Option (Grid 12) := box27686_24_gram1170_rightRows.map Grid.ofRows
theorem box27686_24_gram1170_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1122_right 0 0 1 10 (72042579107136) true = box27686_24_gram1170_right := by decide +kernel

theorem box27686_24_gram1171_run : box27686_24_gram1170_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1170_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1170_left

def box27686_24_gram1171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1170_left 0 0 3 7 (90191445375991) false).map Grid.toRows)
def box27686_24_gram1171_left : Option (Grid 12) := box27686_24_gram1171_leftRows.map Grid.ofRows
theorem box27686_24_gram1171_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1170_left 0 0 3 7 (90191445375991) false = box27686_24_gram1171_left := by decide +kernel

def box27686_24_gram1171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1170_left 0 0 3 7 (90191445375991) true).map Grid.toRows)
def box27686_24_gram1171_right : Option (Grid 12) := box27686_24_gram1171_rightRows.map Grid.ofRows
theorem box27686_24_gram1171_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1170_left 0 0 3 7 (90191445375991) true = box27686_24_gram1171_right := by decide +kernel

theorem box27686_24_gram1172_run : box27686_24_gram1171_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1171_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1171_left

def box27686_24_gram1172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1171_left 0 0 1 7 (-49315370295798) false).map Grid.toRows)
def box27686_24_gram1172_left : Option (Grid 12) := box27686_24_gram1172_leftRows.map Grid.ofRows
theorem box27686_24_gram1172_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1171_left 0 0 1 7 (-49315370295798) false = box27686_24_gram1172_left := by decide +kernel

def box27686_24_gram1172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1171_left 0 0 1 7 (-49315370295798) true).map Grid.toRows)
def box27686_24_gram1172_right : Option (Grid 12) := box27686_24_gram1172_rightRows.map Grid.ofRows
theorem box27686_24_gram1172_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1171_left 0 0 1 7 (-49315370295798) true = box27686_24_gram1172_right := by decide +kernel

theorem box27686_24_gram1176_run : box27686_24_gram1172_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1172_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1172_right

def box27686_24_gram1176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1172_right 0 0 1 10 (49315370295797) false).map Grid.toRows)
def box27686_24_gram1176_left : Option (Grid 12) := box27686_24_gram1176_leftRows.map Grid.ofRows
theorem box27686_24_gram1176_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1172_right 0 0 1 10 (49315370295797) false = box27686_24_gram1176_left := by decide +kernel

def box27686_24_gram1176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1172_right 0 0 1 10 (49315370295797) true).map Grid.toRows)
def box27686_24_gram1176_right : Option (Grid 12) := box27686_24_gram1176_rightRows.map Grid.ofRows
theorem box27686_24_gram1176_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1172_right 0 0 1 10 (49315370295797) true = box27686_24_gram1176_right := by decide +kernel

theorem box27686_24_gram1190_run : box27686_24_gram1176_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1176_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1176_right

def box27686_24_gram1190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1176_right 0 0 3 7 (78370006716073) false).map Grid.toRows)
def box27686_24_gram1190_left : Option (Grid 12) := box27686_24_gram1190_leftRows.map Grid.ofRows
theorem box27686_24_gram1190_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1176_right 0 0 3 7 (78370006716073) false = box27686_24_gram1190_left := by decide +kernel

def box27686_24_gram1190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1176_right 0 0 3 7 (78370006716073) true).map Grid.toRows)
def box27686_24_gram1190_right : Option (Grid 12) := box27686_24_gram1190_rightRows.map Grid.ofRows
theorem box27686_24_gram1190_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1176_right 0 0 3 7 (78370006716073) true = box27686_24_gram1190_right := by decide +kernel

theorem box27686_24_gram1211_run : box27686_24_gram1171_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1171_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1171_right

def box27686_24_gram1211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1171_right 0 0 1 7 (-49315370295798) false).map Grid.toRows)
def box27686_24_gram1211_left : Option (Grid 12) := box27686_24_gram1211_leftRows.map Grid.ofRows
theorem box27686_24_gram1211_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1171_right 0 0 1 7 (-49315370295798) false = box27686_24_gram1211_left := by decide +kernel

def box27686_24_gram1211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1171_right 0 0 1 7 (-49315370295798) true).map Grid.toRows)
def box27686_24_gram1211_right : Option (Grid 12) := box27686_24_gram1211_rightRows.map Grid.ofRows
theorem box27686_24_gram1211_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1171_right 0 0 1 7 (-49315370295798) true = box27686_24_gram1211_right := by decide +kernel

theorem box27686_24_gram1215_run : box27686_24_gram1211_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1211_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1211_right

def box27686_24_gram1215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1211_right 0 0 1 10 (49315370295797) false).map Grid.toRows)
def box27686_24_gram1215_left : Option (Grid 12) := box27686_24_gram1215_leftRows.map Grid.ofRows
theorem box27686_24_gram1215_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1211_right 0 0 1 10 (49315370295797) false = box27686_24_gram1215_left := by decide +kernel

def box27686_24_gram1215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1211_right 0 0 1 10 (49315370295797) true).map Grid.toRows)
def box27686_24_gram1215_right : Option (Grid 12) := box27686_24_gram1215_rightRows.map Grid.ofRows
theorem box27686_24_gram1215_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1211_right 0 0 1 10 (49315370295797) true = box27686_24_gram1215_right := by decide +kernel

theorem box27686_24_gram1227_run : box27686_24_gram1215_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1215_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1215_right

def box27686_24_gram1227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1215_right 0 0 3 7 (102012884035909) false).map Grid.toRows)
def box27686_24_gram1227_left : Option (Grid 12) := box27686_24_gram1227_leftRows.map Grid.ofRows
theorem box27686_24_gram1227_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1215_right 0 0 3 7 (102012884035909) false = box27686_24_gram1227_left := by decide +kernel

def box27686_24_gram1227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1215_right 0 0 3 7 (102012884035909) true).map Grid.toRows)
def box27686_24_gram1227_right : Option (Grid 12) := box27686_24_gram1227_rightRows.map Grid.ofRows
theorem box27686_24_gram1227_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1215_right 0 0 3 7 (102012884035909) true = box27686_24_gram1227_right := by decide +kernel

theorem box27686_24_gram1254_run : box27686_24_gram1170_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1170_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1170_right

def box27686_24_gram1254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1170_right 0 0 3 7 (90191445375991) false).map Grid.toRows)
def box27686_24_gram1254_left : Option (Grid 12) := box27686_24_gram1254_leftRows.map Grid.ofRows
theorem box27686_24_gram1254_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1170_right 0 0 3 7 (90191445375991) false = box27686_24_gram1254_left := by decide +kernel

def box27686_24_gram1254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1170_right 0 0 3 7 (90191445375991) true).map Grid.toRows)
def box27686_24_gram1254_right : Option (Grid 12) := box27686_24_gram1254_rightRows.map Grid.ofRows
theorem box27686_24_gram1254_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1170_right 0 0 3 7 (90191445375991) true = box27686_24_gram1254_right := by decide +kernel

theorem box27686_24_gram1255_run : box27686_24_gram1254_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1254_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1254_left

def box27686_24_gram1255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1254_left 0 0 1 7 (-49315370295798) false).map Grid.toRows)
def box27686_24_gram1255_left : Option (Grid 12) := box27686_24_gram1255_leftRows.map Grid.ofRows
theorem box27686_24_gram1255_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1254_left 0 0 1 7 (-49315370295798) false = box27686_24_gram1255_left := by decide +kernel

def box27686_24_gram1255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1254_left 0 0 1 7 (-49315370295798) true).map Grid.toRows)
def box27686_24_gram1255_right : Option (Grid 12) := box27686_24_gram1255_rightRows.map Grid.ofRows
theorem box27686_24_gram1255_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1254_left 0 0 1 7 (-49315370295798) true = box27686_24_gram1255_right := by decide +kernel

theorem box27686_24_gram1275_run : box27686_24_gram1255_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1255_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1255_right

def box27686_24_gram1275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1255_right 0 0 1 10 (94769787918475) false).map Grid.toRows)
def box27686_24_gram1275_left : Option (Grid 12) := box27686_24_gram1275_leftRows.map Grid.ofRows
theorem box27686_24_gram1275_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1255_right 0 0 1 10 (94769787918475) false = box27686_24_gram1275_left := by decide +kernel

def box27686_24_gram1275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1255_right 0 0 1 10 (94769787918475) true).map Grid.toRows)
def box27686_24_gram1275_right : Option (Grid 12) := box27686_24_gram1275_rightRows.map Grid.ofRows
theorem box27686_24_gram1275_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1255_right 0 0 1 10 (94769787918475) true = box27686_24_gram1275_right := by decide +kernel

theorem box27686_24_gram1276_run : box27686_24_gram1275_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1275_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1275_left

def box27686_24_gram1276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1275_left 0 0 3 7 (78370006716073) false).map Grid.toRows)
def box27686_24_gram1276_left : Option (Grid 12) := box27686_24_gram1276_leftRows.map Grid.ofRows
theorem box27686_24_gram1276_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1275_left 0 0 3 7 (78370006716073) false = box27686_24_gram1276_left := by decide +kernel

def box27686_24_gram1276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1275_left 0 0 3 7 (78370006716073) true).map Grid.toRows)
def box27686_24_gram1276_right : Option (Grid 12) := box27686_24_gram1276_rightRows.map Grid.ofRows
theorem box27686_24_gram1276_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1275_left 0 0 3 7 (78370006716073) true = box27686_24_gram1276_right := by decide +kernel

def box27686_24_gram1288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1276_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_24_gram1288_run0 : Option (Grid 12) := box27686_24_gram1288_run0Rows.map Grid.ofRows
theorem box27686_24_gram1288_run0_eq : (box27686_24_gram1276_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_24_gram1288_run0 := by decide +kernel

theorem box27686_24_gram1288_run : box27686_24_gram1276_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_24_gram1288_run0 :=
  box27686_24_gram1288_run0_eq

def box27686_24_gram1288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1288_run0 0 0 1 7 (-37951765890128) false).map Grid.toRows)
def box27686_24_gram1288_left : Option (Grid 12) := box27686_24_gram1288_leftRows.map Grid.ofRows
theorem box27686_24_gram1288_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1288_run0 0 0 1 7 (-37951765890128) false = box27686_24_gram1288_left := by decide +kernel

def box27686_24_gram1288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1288_run0 0 0 1 7 (-37951765890128) true).map Grid.toRows)
def box27686_24_gram1288_right : Option (Grid 12) := box27686_24_gram1288_rightRows.map Grid.ofRows
theorem box27686_24_gram1288_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1288_run0 0 0 1 7 (-37951765890128) true = box27686_24_gram1288_right := by decide +kernel

theorem box27686_24_gram1305_run : box27686_24_gram1275_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1275_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1275_right

def box27686_24_gram1305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1275_right 0 0 3 7 (78370006716073) false).map Grid.toRows)
def box27686_24_gram1305_left : Option (Grid 12) := box27686_24_gram1305_leftRows.map Grid.ofRows
theorem box27686_24_gram1305_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1275_right 0 0 3 7 (78370006716073) false = box27686_24_gram1305_left := by decide +kernel

def box27686_24_gram1305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1275_right 0 0 3 7 (78370006716073) true).map Grid.toRows)
def box27686_24_gram1305_right : Option (Grid 12) := box27686_24_gram1305_rightRows.map Grid.ofRows
theorem box27686_24_gram1305_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1275_right 0 0 3 7 (78370006716073) true = box27686_24_gram1305_right := by decide +kernel

theorem box27686_24_gram1340_run : box27686_24_gram1254_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1254_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1254_right

def box27686_24_gram1340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1254_right 0 0 1 7 (-49315370295798) false).map Grid.toRows)
def box27686_24_gram1340_left : Option (Grid 12) := box27686_24_gram1340_leftRows.map Grid.ofRows
theorem box27686_24_gram1340_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1254_right 0 0 1 7 (-49315370295798) false = box27686_24_gram1340_left := by decide +kernel

def box27686_24_gram1340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1254_right 0 0 1 7 (-49315370295798) true).map Grid.toRows)
def box27686_24_gram1340_right : Option (Grid 12) := box27686_24_gram1340_rightRows.map Grid.ofRows
theorem box27686_24_gram1340_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1254_right 0 0 1 7 (-49315370295798) true = box27686_24_gram1340_right := by decide +kernel

theorem box27686_24_gram1341_run : box27686_24_gram1340_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1340_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1340_left

def box27686_24_gram1341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1340_left 0 0 1 10 (94769787918475) false).map Grid.toRows)
def box27686_24_gram1341_left : Option (Grid 12) := box27686_24_gram1341_leftRows.map Grid.ofRows
theorem box27686_24_gram1341_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1340_left 0 0 1 10 (94769787918475) false = box27686_24_gram1341_left := by decide +kernel

def box27686_24_gram1341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1340_left 0 0 1 10 (94769787918475) true).map Grid.toRows)
def box27686_24_gram1341_right : Option (Grid 12) := box27686_24_gram1341_rightRows.map Grid.ofRows
theorem box27686_24_gram1341_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1340_left 0 0 1 10 (94769787918475) true = box27686_24_gram1341_right := by decide +kernel

theorem box27686_24_gram1368_run : box27686_24_gram1340_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1340_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1340_right

def box27686_24_gram1368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1340_right 0 0 1 10 (94769787918475) false).map Grid.toRows)
def box27686_24_gram1368_left : Option (Grid 12) := box27686_24_gram1368_leftRows.map Grid.ofRows
theorem box27686_24_gram1368_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1340_right 0 0 1 10 (94769787918475) false = box27686_24_gram1368_left := by decide +kernel

def box27686_24_gram1368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1340_right 0 0 1 10 (94769787918475) true).map Grid.toRows)
def box27686_24_gram1368_right : Option (Grid 12) := box27686_24_gram1368_rightRows.map Grid.ofRows
theorem box27686_24_gram1368_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1340_right 0 0 1 10 (94769787918475) true = box27686_24_gram1368_right := by decide +kernel

theorem box27686_24_gram1369_run : box27686_24_gram1368_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1368_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1368_left

def box27686_24_gram1369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1368_left 0 0 3 7 (102012884035909) false).map Grid.toRows)
def box27686_24_gram1369_left : Option (Grid 12) := box27686_24_gram1369_leftRows.map Grid.ofRows
theorem box27686_24_gram1369_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1368_left 0 0 3 7 (102012884035909) false = box27686_24_gram1369_left := by decide +kernel

def box27686_24_gram1369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1368_left 0 0 3 7 (102012884035909) true).map Grid.toRows)
def box27686_24_gram1369_right : Option (Grid 12) := box27686_24_gram1369_rightRows.map Grid.ofRows
theorem box27686_24_gram1369_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1368_left 0 0 3 7 (102012884035909) true = box27686_24_gram1369_right := by decide +kernel

def box27686_24_gram1370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1369_left.bind (run row27686Orientation.signs 3 0x927332707031))).map Grid.toRows)
def box27686_24_gram1370_run0 : Option (Grid 12) := box27686_24_gram1370_run0Rows.map Grid.ofRows
theorem box27686_24_gram1370_run0_eq : (box27686_24_gram1369_left.bind (run row27686Orientation.signs 3 0x927332707031)) = box27686_24_gram1370_run0 := by decide +kernel

theorem box27686_24_gram1370_run : box27686_24_gram1369_left.bind (run row27686Orientation.signs 3 0x927332707031) = box27686_24_gram1370_run0 :=
  box27686_24_gram1370_run0_eq

def box27686_24_gram1370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1370_run0 0 0 1 7 (-37951765890128) false).map Grid.toRows)
def box27686_24_gram1370_left : Option (Grid 12) := box27686_24_gram1370_leftRows.map Grid.ofRows
theorem box27686_24_gram1370_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1370_run0 0 0 1 7 (-37951765890128) false = box27686_24_gram1370_left := by decide +kernel

def box27686_24_gram1370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1370_run0 0 0 1 7 (-37951765890128) true).map Grid.toRows)
def box27686_24_gram1370_right : Option (Grid 12) := box27686_24_gram1370_rightRows.map Grid.ofRows
theorem box27686_24_gram1370_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1370_run0 0 0 1 7 (-37951765890128) true = box27686_24_gram1370_right := by decide +kernel

def box27686_24_gram1391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1369_right.bind (run row27686Orientation.signs 3 0x927332707031))).map Grid.toRows)
def box27686_24_gram1391_run0 : Option (Grid 12) := box27686_24_gram1391_run0Rows.map Grid.ofRows
theorem box27686_24_gram1391_run0_eq : (box27686_24_gram1369_right.bind (run row27686Orientation.signs 3 0x927332707031)) = box27686_24_gram1391_run0 := by decide +kernel

theorem box27686_24_gram1391_run : box27686_24_gram1369_right.bind (run row27686Orientation.signs 3 0x927332707031) = box27686_24_gram1391_run0 :=
  box27686_24_gram1391_run0_eq

def box27686_24_gram1391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1391_run0 0 0 1 7 (-37951765890128) false).map Grid.toRows)
def box27686_24_gram1391_left : Option (Grid 12) := box27686_24_gram1391_leftRows.map Grid.ofRows
theorem box27686_24_gram1391_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1391_run0 0 0 1 7 (-37951765890128) false = box27686_24_gram1391_left := by decide +kernel

def box27686_24_gram1391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1391_run0 0 0 1 7 (-37951765890128) true).map Grid.toRows)
def box27686_24_gram1391_right : Option (Grid 12) := box27686_24_gram1391_rightRows.map Grid.ofRows
theorem box27686_24_gram1391_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1391_run0 0 0 1 7 (-37951765890128) true = box27686_24_gram1391_right := by decide +kernel

theorem box27686_24_gram1414_run : box27686_24_gram1368_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1368_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1368_right

def box27686_24_gram1414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1368_right 0 0 3 7 (102012884035909) false).map Grid.toRows)
def box27686_24_gram1414_left : Option (Grid 12) := box27686_24_gram1414_leftRows.map Grid.ofRows
theorem box27686_24_gram1414_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1368_right 0 0 3 7 (102012884035909) false = box27686_24_gram1414_left := by decide +kernel

def box27686_24_gram1414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1368_right 0 0 3 7 (102012884035909) true).map Grid.toRows)
def box27686_24_gram1414_right : Option (Grid 12) := box27686_24_gram1414_rightRows.map Grid.ofRows
theorem box27686_24_gram1414_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1368_right 0 0 3 7 (102012884035909) true = box27686_24_gram1414_right := by decide +kernel

def box27686_24_gram1415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1414_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_24_gram1415_run0 : Option (Grid 12) := box27686_24_gram1415_run0Rows.map Grid.ofRows
theorem box27686_24_gram1415_run0_eq : (box27686_24_gram1414_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_24_gram1415_run0 := by decide +kernel

theorem box27686_24_gram1415_run : box27686_24_gram1414_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_24_gram1415_run0 :=
  box27686_24_gram1415_run0_eq

def box27686_24_gram1415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1415_run0 0 0 1 7 (-37951765890128) false).map Grid.toRows)
def box27686_24_gram1415_left : Option (Grid 12) := box27686_24_gram1415_leftRows.map Grid.ofRows
theorem box27686_24_gram1415_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1415_run0 0 0 1 7 (-37951765890128) false = box27686_24_gram1415_left := by decide +kernel

def box27686_24_gram1415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1415_run0 0 0 1 7 (-37951765890128) true).map Grid.toRows)
def box27686_24_gram1415_right : Option (Grid 12) := box27686_24_gram1415_rightRows.map Grid.ofRows
theorem box27686_24_gram1415_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1415_run0 0 0 1 7 (-37951765890128) true = box27686_24_gram1415_right := by decide +kernel

def box27686_24_gram1446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1414_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_24_gram1446_run0 : Option (Grid 12) := box27686_24_gram1446_run0Rows.map Grid.ofRows
theorem box27686_24_gram1446_run0_eq : (box27686_24_gram1414_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_24_gram1446_run0 := by decide +kernel

theorem box27686_24_gram1446_run : box27686_24_gram1414_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_24_gram1446_run0 :=
  box27686_24_gram1446_run0_eq

def box27686_24_gram1446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1446_run0 0 0 1 7 (-37951765890128) false).map Grid.toRows)
def box27686_24_gram1446_left : Option (Grid 12) := box27686_24_gram1446_leftRows.map Grid.ofRows
theorem box27686_24_gram1446_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1446_run0 0 0 1 7 (-37951765890128) false = box27686_24_gram1446_left := by decide +kernel

def box27686_24_gram1446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1446_run0 0 0 1 7 (-37951765890128) true).map Grid.toRows)
def box27686_24_gram1446_right : Option (Grid 12) := box27686_24_gram1446_rightRows.map Grid.ofRows
theorem box27686_24_gram1446_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1446_run0 0 0 1 7 (-37951765890128) true = box27686_24_gram1446_right := by decide +kernel

theorem box27686_24_gram1471_run : box27686_24_gram889_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram889_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram889_right

def box27686_24_gram1471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram889_right 0 0 3 7 (66548568056155) false).map Grid.toRows)
def box27686_24_gram1471_left : Option (Grid 12) := box27686_24_gram1471_leftRows.map Grid.ofRows
theorem box27686_24_gram1471_left_eq : splitChild? row27686Orientation.signs box27686_24_gram889_right 0 0 3 7 (66548568056155) false = box27686_24_gram1471_left := by decide +kernel

def box27686_24_gram1471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram889_right 0 0 3 7 (66548568056155) true).map Grid.toRows)
def box27686_24_gram1471_right : Option (Grid 12) := box27686_24_gram1471_rightRows.map Grid.ofRows
theorem box27686_24_gram1471_right_eq : splitChild? row27686Orientation.signs box27686_24_gram889_right 0 0 3 7 (66548568056155) true = box27686_24_gram1471_right := by decide +kernel

theorem box27686_24_gram1472_run : box27686_24_gram1471_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1471_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1471_left

def box27686_24_gram1472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1471_left 0 0 1 7 (-72042579107137) false).map Grid.toRows)
def box27686_24_gram1472_left : Option (Grid 12) := box27686_24_gram1472_leftRows.map Grid.ofRows
theorem box27686_24_gram1472_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1471_left 0 0 1 7 (-72042579107137) false = box27686_24_gram1472_left := by decide +kernel

def box27686_24_gram1472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1471_left 0 0 1 7 (-72042579107137) true).map Grid.toRows)
def box27686_24_gram1472_right : Option (Grid 12) := box27686_24_gram1472_rightRows.map Grid.ofRows
theorem box27686_24_gram1472_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1471_left 0 0 1 7 (-72042579107137) true = box27686_24_gram1472_right := by decide +kernel

theorem box27686_24_gram1473_run : box27686_24_gram1472_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1472_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1472_left

def box27686_24_gram1473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1472_left 0 0 1 10 (162951414352494) false).map Grid.toRows)
def box27686_24_gram1473_left : Option (Grid 12) := box27686_24_gram1473_leftRows.map Grid.ofRows
theorem box27686_24_gram1473_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1472_left 0 0 1 10 (162951414352494) false = box27686_24_gram1473_left := by decide +kernel

def box27686_24_gram1473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1472_left 0 0 1 10 (162951414352494) true).map Grid.toRows)
def box27686_24_gram1473_right : Option (Grid 12) := box27686_24_gram1473_rightRows.map Grid.ofRows
theorem box27686_24_gram1473_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1472_left 0 0 1 10 (162951414352494) true = box27686_24_gram1473_right := by decide +kernel

theorem box27686_24_gram1474_run : box27686_24_gram1473_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1473_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1473_left

def box27686_24_gram1474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1473_left 0 0 3 7 (42905690736319) false).map Grid.toRows)
def box27686_24_gram1474_left : Option (Grid 12) := box27686_24_gram1474_leftRows.map Grid.ofRows
theorem box27686_24_gram1474_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1473_left 0 0 3 7 (42905690736319) false = box27686_24_gram1474_left := by decide +kernel

def box27686_24_gram1474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1473_left 0 0 3 7 (42905690736319) true).map Grid.toRows)
def box27686_24_gram1474_right : Option (Grid 12) := box27686_24_gram1474_rightRows.map Grid.ofRows
theorem box27686_24_gram1474_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1473_left 0 0 3 7 (42905690736319) true = box27686_24_gram1474_right := by decide +kernel

theorem box27686_24_gram1475_run : box27686_24_gram1474_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1474_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1474_left

def box27686_24_gram1475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1474_left 0 0 1 7 (-94769787918477) false).map Grid.toRows)
def box27686_24_gram1475_left : Option (Grid 12) := box27686_24_gram1475_leftRows.map Grid.ofRows
theorem box27686_24_gram1475_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1474_left 0 0 1 7 (-94769787918477) false = box27686_24_gram1475_left := by decide +kernel

def box27686_24_gram1475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1474_left 0 0 1 7 (-94769787918477) true).map Grid.toRows)
def box27686_24_gram1475_right : Option (Grid 12) := box27686_24_gram1475_rightRows.map Grid.ofRows
theorem box27686_24_gram1475_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1474_left 0 0 1 7 (-94769787918477) true = box27686_24_gram1475_right := by decide +kernel

def box27686_24_gram1476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1475_left.bind (run row27686Orientation.signs 6 0x4371a94143a7a471a3717031))).map Grid.toRows)
def box27686_24_gram1476_run0 : Option (Grid 12) := box27686_24_gram1476_run0Rows.map Grid.ofRows
theorem box27686_24_gram1476_run0_eq : (box27686_24_gram1475_left.bind (run row27686Orientation.signs 6 0x4371a94143a7a471a3717031)) = box27686_24_gram1476_run0 := by decide +kernel

theorem box27686_24_gram1476_run : box27686_24_gram1475_left.bind (run row27686Orientation.signs 6 0x4371a94143a7a471a3717031) = box27686_24_gram1476_run0 :=
  box27686_24_gram1476_run0_eq

def box27686_24_gram1476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1476_run0 0 0 1 10 (140224205541154) false).map Grid.toRows)
def box27686_24_gram1476_left : Option (Grid 12) := box27686_24_gram1476_leftRows.map Grid.ofRows
theorem box27686_24_gram1476_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1476_run0 0 0 1 10 (140224205541154) false = box27686_24_gram1476_left := by decide +kernel

def box27686_24_gram1476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1476_run0 0 0 1 10 (140224205541154) true).map Grid.toRows)
def box27686_24_gram1476_right : Option (Grid 12) := box27686_24_gram1476_rightRows.map Grid.ofRows
theorem box27686_24_gram1476_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1476_run0 0 0 1 10 (140224205541154) true = box27686_24_gram1476_right := by decide +kernel

def box27686_24_gram1511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1475_right.bind (run row27686Orientation.signs 9 0x954192305471327043a775a1a471a3717031))).map Grid.toRows)
def box27686_24_gram1511_run0 : Option (Grid 12) := box27686_24_gram1511_run0Rows.map Grid.ofRows
theorem box27686_24_gram1511_run0_eq : (box27686_24_gram1475_right.bind (run row27686Orientation.signs 9 0x954192305471327043a775a1a471a3717031)) = box27686_24_gram1511_run0 := by decide +kernel

theorem box27686_24_gram1511_run : box27686_24_gram1475_right.bind (run row27686Orientation.signs 9 0x954192305471327043a775a1a471a3717031) = box27686_24_gram1511_run0 :=
  box27686_24_gram1511_run0_eq

def box27686_24_gram1511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1511_run0 0 0 1 10 (140224205541154) false).map Grid.toRows)
def box27686_24_gram1511_left : Option (Grid 12) := box27686_24_gram1511_leftRows.map Grid.ofRows
theorem box27686_24_gram1511_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1511_run0 0 0 1 10 (140224205541154) false = box27686_24_gram1511_left := by decide +kernel

def box27686_24_gram1511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1511_run0 0 0 1 10 (140224205541154) true).map Grid.toRows)
def box27686_24_gram1511_right : Option (Grid 12) := box27686_24_gram1511_rightRows.map Grid.ofRows
theorem box27686_24_gram1511_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1511_run0 0 0 1 10 (140224205541154) true = box27686_24_gram1511_right := by decide +kernel

theorem box27686_24_gram1533_run : box27686_24_gram1511_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1511_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1511_right

def box27686_24_gram1533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1511_right 0 0 3 7 (31084252076401) false).map Grid.toRows)
def box27686_24_gram1533_left : Option (Grid 12) := box27686_24_gram1533_leftRows.map Grid.ofRows
theorem box27686_24_gram1533_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1511_right 0 0 3 7 (31084252076401) false = box27686_24_gram1533_left := by decide +kernel

def box27686_24_gram1533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1511_right 0 0 3 7 (31084252076401) true).map Grid.toRows)
def box27686_24_gram1533_right : Option (Grid 12) := box27686_24_gram1533_rightRows.map Grid.ofRows
theorem box27686_24_gram1533_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1511_right 0 0 3 7 (31084252076401) true = box27686_24_gram1533_right := by decide +kernel

theorem box27686_24_gram1562_run : box27686_24_gram1474_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1474_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1474_right

def box27686_24_gram1562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1474_right 0 0 1 7 (-94769787918477) false).map Grid.toRows)
def box27686_24_gram1562_left : Option (Grid 12) := box27686_24_gram1562_leftRows.map Grid.ofRows
theorem box27686_24_gram1562_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1474_right 0 0 1 7 (-94769787918477) false = box27686_24_gram1562_left := by decide +kernel

def box27686_24_gram1562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1474_right 0 0 1 7 (-94769787918477) true).map Grid.toRows)
def box27686_24_gram1562_right : Option (Grid 12) := box27686_24_gram1562_rightRows.map Grid.ofRows
theorem box27686_24_gram1562_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1474_right 0 0 1 7 (-94769787918477) true = box27686_24_gram1562_right := by decide +kernel

def box27686_24_gram1584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1562_right.bind (run row27686Orientation.signs 4 0x43a7a471a3717031))).map Grid.toRows)
def box27686_24_gram1584_run0 : Option (Grid 12) := box27686_24_gram1584_run0Rows.map Grid.ofRows
theorem box27686_24_gram1584_run0_eq : (box27686_24_gram1562_right.bind (run row27686Orientation.signs 4 0x43a7a471a3717031)) = box27686_24_gram1584_run0 := by decide +kernel

theorem box27686_24_gram1584_run : box27686_24_gram1562_right.bind (run row27686Orientation.signs 4 0x43a7a471a3717031) = box27686_24_gram1584_run0 :=
  box27686_24_gram1584_run0_eq

def box27686_24_gram1584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1584_run0 0 0 1 10 (140224205541154) false).map Grid.toRows)
def box27686_24_gram1584_left : Option (Grid 12) := box27686_24_gram1584_leftRows.map Grid.ofRows
theorem box27686_24_gram1584_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1584_run0 0 0 1 10 (140224205541154) false = box27686_24_gram1584_left := by decide +kernel

def box27686_24_gram1584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1584_run0 0 0 1 10 (140224205541154) true).map Grid.toRows)
def box27686_24_gram1584_right : Option (Grid 12) := box27686_24_gram1584_rightRows.map Grid.ofRows
theorem box27686_24_gram1584_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1584_run0 0 0 1 10 (140224205541154) true = box27686_24_gram1584_right := by decide +kernel

def box27686_24_gram1606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1584_right.bind (run row27686Orientation.signs 2 0x954154a1))).map Grid.toRows)
def box27686_24_gram1606_run0 : Option (Grid 12) := box27686_24_gram1606_run0Rows.map Grid.ofRows
theorem box27686_24_gram1606_run0_eq : (box27686_24_gram1584_right.bind (run row27686Orientation.signs 2 0x954154a1)) = box27686_24_gram1606_run0 := by decide +kernel

theorem box27686_24_gram1606_run : box27686_24_gram1584_right.bind (run row27686Orientation.signs 2 0x954154a1) = box27686_24_gram1606_run0 :=
  box27686_24_gram1606_run0_eq

def box27686_24_gram1606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1606_run0 0 0 3 7 (54727129396237) false).map Grid.toRows)
def box27686_24_gram1606_left : Option (Grid 12) := box27686_24_gram1606_leftRows.map Grid.ofRows
theorem box27686_24_gram1606_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1606_run0 0 0 3 7 (54727129396237) false = box27686_24_gram1606_left := by decide +kernel

def box27686_24_gram1606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1606_run0 0 0 3 7 (54727129396237) true).map Grid.toRows)
def box27686_24_gram1606_right : Option (Grid 12) := box27686_24_gram1606_rightRows.map Grid.ofRows
theorem box27686_24_gram1606_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1606_run0 0 0 3 7 (54727129396237) true = box27686_24_gram1606_right := by decide +kernel

def box27686_24_gram1635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1473_right.bind (run row27686Orientation.signs 1 0xa351))).map Grid.toRows)
def box27686_24_gram1635_run0 : Option (Grid 12) := box27686_24_gram1635_run0Rows.map Grid.ofRows
theorem box27686_24_gram1635_run0_eq : (box27686_24_gram1473_right.bind (run row27686Orientation.signs 1 0xa351)) = box27686_24_gram1635_run0 := by decide +kernel

theorem box27686_24_gram1635_run : box27686_24_gram1473_right.bind (run row27686Orientation.signs 1 0xa351) = box27686_24_gram1635_run0 :=
  box27686_24_gram1635_run0_eq

def box27686_24_gram1635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1635_run0 0 0 3 7 (42905690736319) false).map Grid.toRows)
def box27686_24_gram1635_left : Option (Grid 12) := box27686_24_gram1635_leftRows.map Grid.ofRows
theorem box27686_24_gram1635_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1635_run0 0 0 3 7 (42905690736319) false = box27686_24_gram1635_left := by decide +kernel

def box27686_24_gram1635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1635_run0 0 0 3 7 (42905690736319) true).map Grid.toRows)
def box27686_24_gram1635_right : Option (Grid 12) := box27686_24_gram1635_rightRows.map Grid.ofRows
theorem box27686_24_gram1635_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1635_run0 0 0 3 7 (42905690736319) true = box27686_24_gram1635_right := by decide +kernel

theorem box27686_24_gram1672_run : box27686_24_gram1472_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1472_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1472_right

def box27686_24_gram1672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1472_right 0 0 1 10 (161660093152880) false).map Grid.toRows)
def box27686_24_gram1672_left : Option (Grid 12) := box27686_24_gram1672_leftRows.map Grid.ofRows
theorem box27686_24_gram1672_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1472_right 0 0 1 10 (161660093152880) false = box27686_24_gram1672_left := by decide +kernel

def box27686_24_gram1672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1472_right 0 0 1 10 (161660093152880) true).map Grid.toRows)
def box27686_24_gram1672_right : Option (Grid 12) := box27686_24_gram1672_rightRows.map Grid.ofRows
theorem box27686_24_gram1672_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1472_right 0 0 1 10 (161660093152880) true = box27686_24_gram1672_right := by decide +kernel

theorem box27686_24_gram1673_run : box27686_24_gram1672_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1672_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1672_left

def box27686_24_gram1673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1672_left 0 0 3 7 (42905690736319) false).map Grid.toRows)
def box27686_24_gram1673_left : Option (Grid 12) := box27686_24_gram1673_leftRows.map Grid.ofRows
theorem box27686_24_gram1673_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1672_left 0 0 3 7 (42905690736319) false = box27686_24_gram1673_left := by decide +kernel

def box27686_24_gram1673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1672_left 0 0 3 7 (42905690736319) true).map Grid.toRows)
def box27686_24_gram1673_right : Option (Grid 12) := box27686_24_gram1673_rightRows.map Grid.ofRows
theorem box27686_24_gram1673_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1672_left 0 0 3 7 (42905690736319) true = box27686_24_gram1673_right := by decide +kernel

def box27686_24_gram1674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1673_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_24_gram1674_run0 : Option (Grid 12) := box27686_24_gram1674_run0Rows.map Grid.ofRows
theorem box27686_24_gram1674_run0_eq : (box27686_24_gram1673_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_24_gram1674_run0 := by decide +kernel

theorem box27686_24_gram1674_run : box27686_24_gram1673_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_24_gram1674_run0 :=
  box27686_24_gram1674_run0_eq

def box27686_24_gram1674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1674_run0 0 0 1 7 (-49315370295798) false).map Grid.toRows)
def box27686_24_gram1674_left : Option (Grid 12) := box27686_24_gram1674_leftRows.map Grid.ofRows
theorem box27686_24_gram1674_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1674_run0 0 0 1 7 (-49315370295798) false = box27686_24_gram1674_left := by decide +kernel

def box27686_24_gram1674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1674_run0 0 0 1 7 (-49315370295798) true).map Grid.toRows)
def box27686_24_gram1674_right : Option (Grid 12) := box27686_24_gram1674_rightRows.map Grid.ofRows
theorem box27686_24_gram1674_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1674_run0 0 0 1 7 (-49315370295798) true = box27686_24_gram1674_right := by decide +kernel

def box27686_24_gram1675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1674_left.bind (run row27686Orientation.signs 2 0x9230a371))).map Grid.toRows)
def box27686_24_gram1675_run0 : Option (Grid 12) := box27686_24_gram1675_run0Rows.map Grid.ofRows
theorem box27686_24_gram1675_run0_eq : (box27686_24_gram1674_left.bind (run row27686Orientation.signs 2 0x9230a371)) = box27686_24_gram1675_run0 := by decide +kernel

theorem box27686_24_gram1675_run : box27686_24_gram1674_left.bind (run row27686Orientation.signs 2 0x9230a371) = box27686_24_gram1675_run0 :=
  box27686_24_gram1675_run0_eq

def box27686_24_gram1675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1675_run0 0 0 1 10 (139578544941347) false).map Grid.toRows)
def box27686_24_gram1675_left : Option (Grid 12) := box27686_24_gram1675_leftRows.map Grid.ofRows
theorem box27686_24_gram1675_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1675_run0 0 0 1 10 (139578544941347) false = box27686_24_gram1675_left := by decide +kernel

def box27686_24_gram1675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1675_run0 0 0 1 10 (139578544941347) true).map Grid.toRows)
def box27686_24_gram1675_right : Option (Grid 12) := box27686_24_gram1675_rightRows.map Grid.ofRows
theorem box27686_24_gram1675_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1675_run0 0 0 1 10 (139578544941347) true = box27686_24_gram1675_right := by decide +kernel

def box27686_24_gram1676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1675_left.bind (run row27686Orientation.signs 4 0x954143a754a1a471))).map Grid.toRows)
def box27686_24_gram1676_run0 : Option (Grid 12) := box27686_24_gram1676_run0Rows.map Grid.ofRows
theorem box27686_24_gram1676_run0_eq : (box27686_24_gram1675_left.bind (run row27686Orientation.signs 4 0x954143a754a1a471)) = box27686_24_gram1676_run0 := by decide +kernel

theorem box27686_24_gram1676_run : box27686_24_gram1675_left.bind (run row27686Orientation.signs 4 0x954143a754a1a471) = box27686_24_gram1676_run0 :=
  box27686_24_gram1676_run0_eq

def box27686_24_gram1676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1676_run0 0 0 3 7 (31084252076401) false).map Grid.toRows)
def box27686_24_gram1676_left : Option (Grid 12) := box27686_24_gram1676_leftRows.map Grid.ofRows
theorem box27686_24_gram1676_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1676_run0 0 0 3 7 (31084252076401) false = box27686_24_gram1676_left := by decide +kernel

def box27686_24_gram1676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1676_run0 0 0 3 7 (31084252076401) true).map Grid.toRows)
def box27686_24_gram1676_right : Option (Grid 12) := box27686_24_gram1676_rightRows.map Grid.ofRows
theorem box27686_24_gram1676_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1676_run0 0 0 3 7 (31084252076401) true = box27686_24_gram1676_right := by decide +kernel

def box27686_24_gram1677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1676_left.bind (run row27686Orientation.signs 5 0x2173213032102173a953))).map Grid.toRows)
def box27686_24_gram1677_run0 : Option (Grid 12) := box27686_24_gram1677_run0Rows.map Grid.ofRows
theorem box27686_24_gram1677_run0_eq : (box27686_24_gram1676_left.bind (run row27686Orientation.signs 5 0x2173213032102173a953)) = box27686_24_gram1677_run0 := by decide +kernel

theorem box27686_24_gram1677_run : box27686_24_gram1676_left.bind (run row27686Orientation.signs 5 0x2173213032102173a953) = box27686_24_gram1677_run0 :=
  box27686_24_gram1677_run0_eq

def box27686_24_gram1677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1677_run0 0 0 1 7 (-60678974701468) false).map Grid.toRows)
def box27686_24_gram1677_left : Option (Grid 12) := box27686_24_gram1677_leftRows.map Grid.ofRows
theorem box27686_24_gram1677_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1677_run0 0 0 1 7 (-60678974701468) false = box27686_24_gram1677_left := by decide +kernel

def box27686_24_gram1677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1677_run0 0 0 1 7 (-60678974701468) true).map Grid.toRows)
def box27686_24_gram1677_right : Option (Grid 12) := box27686_24_gram1677_rightRows.map Grid.ofRows
theorem box27686_24_gram1677_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1677_run0 0 0 1 7 (-60678974701468) true = box27686_24_gram1677_right := by decide +kernel

def box27686_24_gram1705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1675_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_24_gram1705_run0 : Option (Grid 12) := box27686_24_gram1705_run0Rows.map Grid.ofRows
theorem box27686_24_gram1705_run0_eq : (box27686_24_gram1675_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_24_gram1705_run0 := by decide +kernel

theorem box27686_24_gram1705_run : box27686_24_gram1675_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_24_gram1705_run0 :=
  box27686_24_gram1705_run0_eq

def box27686_24_gram1705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1705_run0 0 0 3 7 (31084252076401) false).map Grid.toRows)
def box27686_24_gram1705_left : Option (Grid 12) := box27686_24_gram1705_leftRows.map Grid.ofRows
theorem box27686_24_gram1705_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1705_run0 0 0 3 7 (31084252076401) false = box27686_24_gram1705_left := by decide +kernel

def box27686_24_gram1705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1705_run0 0 0 3 7 (31084252076401) true).map Grid.toRows)
def box27686_24_gram1705_right : Option (Grid 12) := box27686_24_gram1705_rightRows.map Grid.ofRows
theorem box27686_24_gram1705_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1705_run0 0 0 3 7 (31084252076401) true = box27686_24_gram1705_right := by decide +kernel

def box27686_24_gram1728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1674_right.bind (run row27686Orientation.signs 17 0x217353712130321075a32173637253712130321075a321739230213032102173a371))).map Grid.toRows)
def box27686_24_gram1728_run0 : Option (Grid 12) := box27686_24_gram1728_run0Rows.map Grid.ofRows
theorem box27686_24_gram1728_run0_eq : (box27686_24_gram1674_right.bind (run row27686Orientation.signs 17 0x217353712130321075a32173637253712130321075a321739230213032102173a371)) = box27686_24_gram1728_run0 := by decide +kernel

theorem box27686_24_gram1728_run : box27686_24_gram1674_right.bind (run row27686Orientation.signs 17 0x217353712130321075a32173637253712130321075a321739230213032102173a371) = box27686_24_gram1728_run0 :=
  box27686_24_gram1728_run0_eq

def box27686_24_gram1728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1728_run0 0 0 1 10 (139578544941347) false).map Grid.toRows)
def box27686_24_gram1728_left : Option (Grid 12) := box27686_24_gram1728_leftRows.map Grid.ofRows
theorem box27686_24_gram1728_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1728_run0 0 0 1 10 (139578544941347) false = box27686_24_gram1728_left := by decide +kernel

def box27686_24_gram1728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1728_run0 0 0 1 10 (139578544941347) true).map Grid.toRows)
def box27686_24_gram1728_right : Option (Grid 12) := box27686_24_gram1728_rightRows.map Grid.ofRows
theorem box27686_24_gram1728_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1728_run0 0 0 1 10 (139578544941347) true = box27686_24_gram1728_right := by decide +kernel

def box27686_24_gram1729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1728_left.bind (run row27686Orientation.signs 5 0x76536152527375a1a471))).map Grid.toRows)
def box27686_24_gram1729_run0 : Option (Grid 12) := box27686_24_gram1729_run0Rows.map Grid.ofRows
theorem box27686_24_gram1729_run0_eq : (box27686_24_gram1728_left.bind (run row27686Orientation.signs 5 0x76536152527375a1a471)) = box27686_24_gram1729_run0 := by decide +kernel

theorem box27686_24_gram1729_run : box27686_24_gram1728_left.bind (run row27686Orientation.signs 5 0x76536152527375a1a471) = box27686_24_gram1729_run0 :=
  box27686_24_gram1729_run0_eq

def box27686_24_gram1729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1729_run0 0 0 3 7 (31084252076401) false).map Grid.toRows)
def box27686_24_gram1729_left : Option (Grid 12) := box27686_24_gram1729_leftRows.map Grid.ofRows
theorem box27686_24_gram1729_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1729_run0 0 0 3 7 (31084252076401) false = box27686_24_gram1729_left := by decide +kernel

def box27686_24_gram1729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1729_run0 0 0 3 7 (31084252076401) true).map Grid.toRows)
def box27686_24_gram1729_right : Option (Grid 12) := box27686_24_gram1729_rightRows.map Grid.ofRows
theorem box27686_24_gram1729_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1729_run0 0 0 3 7 (31084252076401) true = box27686_24_gram1729_right := by decide +kernel

theorem box27686_24_gram1773_run : box27686_24_gram1673_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1673_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1673_right

def box27686_24_gram1773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1673_right 0 0 1 7 (-49315370295798) false).map Grid.toRows)
def box27686_24_gram1773_left : Option (Grid 12) := box27686_24_gram1773_leftRows.map Grid.ofRows
theorem box27686_24_gram1773_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1673_right 0 0 1 7 (-49315370295798) false = box27686_24_gram1773_left := by decide +kernel

def box27686_24_gram1773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1673_right 0 0 1 7 (-49315370295798) true).map Grid.toRows)
def box27686_24_gram1773_right : Option (Grid 12) := box27686_24_gram1773_rightRows.map Grid.ofRows
theorem box27686_24_gram1773_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1673_right 0 0 1 7 (-49315370295798) true = box27686_24_gram1773_right := by decide +kernel

def box27686_24_gram1774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1773_left.bind (run row27686Orientation.signs 2 0xa3717031))).map Grid.toRows)
def box27686_24_gram1774_run0 : Option (Grid 12) := box27686_24_gram1774_run0Rows.map Grid.ofRows
theorem box27686_24_gram1774_run0_eq : (box27686_24_gram1773_left.bind (run row27686Orientation.signs 2 0xa3717031)) = box27686_24_gram1774_run0 := by decide +kernel

theorem box27686_24_gram1774_run : box27686_24_gram1773_left.bind (run row27686Orientation.signs 2 0xa3717031) = box27686_24_gram1774_run0 :=
  box27686_24_gram1774_run0_eq

def box27686_24_gram1774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1774_run0 0 0 1 10 (139578544941347) false).map Grid.toRows)
def box27686_24_gram1774_left : Option (Grid 12) := box27686_24_gram1774_leftRows.map Grid.ofRows
theorem box27686_24_gram1774_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1774_run0 0 0 1 10 (139578544941347) false = box27686_24_gram1774_left := by decide +kernel

def box27686_24_gram1774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1774_run0 0 0 1 10 (139578544941347) true).map Grid.toRows)
def box27686_24_gram1774_right : Option (Grid 12) := box27686_24_gram1774_rightRows.map Grid.ofRows
theorem box27686_24_gram1774_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1774_run0 0 0 1 10 (139578544941347) true = box27686_24_gram1774_right := by decide +kernel

def box27686_24_gram1775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1774_left.bind (run row27686Orientation.signs 4 0x954143a754a1a471))).map Grid.toRows)
def box27686_24_gram1775_run0 : Option (Grid 12) := box27686_24_gram1775_run0Rows.map Grid.ofRows
theorem box27686_24_gram1775_run0_eq : (box27686_24_gram1774_left.bind (run row27686Orientation.signs 4 0x954143a754a1a471)) = box27686_24_gram1775_run0 := by decide +kernel

theorem box27686_24_gram1775_run : box27686_24_gram1774_left.bind (run row27686Orientation.signs 4 0x954143a754a1a471) = box27686_24_gram1775_run0 :=
  box27686_24_gram1775_run0_eq

def box27686_24_gram1775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1775_run0 0 0 3 7 (54727129396237) false).map Grid.toRows)
def box27686_24_gram1775_left : Option (Grid 12) := box27686_24_gram1775_leftRows.map Grid.ofRows
theorem box27686_24_gram1775_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1775_run0 0 0 3 7 (54727129396237) false = box27686_24_gram1775_left := by decide +kernel

def box27686_24_gram1775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1775_run0 0 0 3 7 (54727129396237) true).map Grid.toRows)
def box27686_24_gram1775_right : Option (Grid 12) := box27686_24_gram1775_rightRows.map Grid.ofRows
theorem box27686_24_gram1775_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1775_run0 0 0 3 7 (54727129396237) true = box27686_24_gram1775_right := by decide +kernel

def box27686_24_gram1806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1774_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_24_gram1806_run0 : Option (Grid 12) := box27686_24_gram1806_run0Rows.map Grid.ofRows
theorem box27686_24_gram1806_run0_eq : (box27686_24_gram1774_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_24_gram1806_run0 := by decide +kernel

theorem box27686_24_gram1806_run : box27686_24_gram1774_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_24_gram1806_run0 :=
  box27686_24_gram1806_run0_eq

def box27686_24_gram1806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1806_run0 0 0 3 7 (54727129396237) false).map Grid.toRows)
def box27686_24_gram1806_left : Option (Grid 12) := box27686_24_gram1806_leftRows.map Grid.ofRows
theorem box27686_24_gram1806_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1806_run0 0 0 3 7 (54727129396237) false = box27686_24_gram1806_left := by decide +kernel

def box27686_24_gram1806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1806_run0 0 0 3 7 (54727129396237) true).map Grid.toRows)
def box27686_24_gram1806_right : Option (Grid 12) := box27686_24_gram1806_rightRows.map Grid.ofRows
theorem box27686_24_gram1806_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1806_run0 0 0 3 7 (54727129396237) true = box27686_24_gram1806_right := by decide +kernel

def box27686_24_gram1839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1773_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_24_gram1839_run0 : Option (Grid 12) := box27686_24_gram1839_run0Rows.map Grid.ofRows
theorem box27686_24_gram1839_run0_eq : (box27686_24_gram1773_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_24_gram1839_run0 := by decide +kernel

theorem box27686_24_gram1839_run : box27686_24_gram1773_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_24_gram1839_run0 :=
  box27686_24_gram1839_run0_eq

def box27686_24_gram1839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1839_run0 0 0 1 10 (139578544941347) false).map Grid.toRows)
def box27686_24_gram1839_left : Option (Grid 12) := box27686_24_gram1839_leftRows.map Grid.ofRows
theorem box27686_24_gram1839_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1839_run0 0 0 1 10 (139578544941347) false = box27686_24_gram1839_left := by decide +kernel

def box27686_24_gram1839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1839_run0 0 0 1 10 (139578544941347) true).map Grid.toRows)
def box27686_24_gram1839_right : Option (Grid 12) := box27686_24_gram1839_rightRows.map Grid.ofRows
theorem box27686_24_gram1839_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1839_run0 0 0 1 10 (139578544941347) true = box27686_24_gram1839_right := by decide +kernel

def box27686_24_gram1840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1839_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
def box27686_24_gram1840_run0 : Option (Grid 12) := box27686_24_gram1840_run0Rows.map Grid.ofRows
theorem box27686_24_gram1840_run0_eq : (box27686_24_gram1839_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_24_gram1840_run0 := by decide +kernel

theorem box27686_24_gram1840_run : box27686_24_gram1839_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_24_gram1840_run0 :=
  box27686_24_gram1840_run0_eq

def box27686_24_gram1840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1840_run0 0 0 3 7 (54727129396237) false).map Grid.toRows)
def box27686_24_gram1840_left : Option (Grid 12) := box27686_24_gram1840_leftRows.map Grid.ofRows
theorem box27686_24_gram1840_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1840_run0 0 0 3 7 (54727129396237) false = box27686_24_gram1840_left := by decide +kernel

def box27686_24_gram1840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1840_run0 0 0 3 7 (54727129396237) true).map Grid.toRows)
def box27686_24_gram1840_right : Option (Grid 12) := box27686_24_gram1840_rightRows.map Grid.ofRows
theorem box27686_24_gram1840_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1840_run0 0 0 3 7 (54727129396237) true = box27686_24_gram1840_right := by decide +kernel

def box27686_24_gram1881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1839_right.bind (run row27686Orientation.signs 6 0xa03175a1a471a351a9319230))).map Grid.toRows)
def box27686_24_gram1881_run0 : Option (Grid 12) := box27686_24_gram1881_run0Rows.map Grid.ofRows
theorem box27686_24_gram1881_run0_eq : (box27686_24_gram1839_right.bind (run row27686Orientation.signs 6 0xa03175a1a471a351a9319230)) = box27686_24_gram1881_run0 := by decide +kernel

theorem box27686_24_gram1881_run : box27686_24_gram1839_right.bind (run row27686Orientation.signs 6 0xa03175a1a471a351a9319230) = box27686_24_gram1881_run0 :=
  box27686_24_gram1881_run0_eq

def box27686_24_gram1881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1881_run0 0 0 3 7 (54727129396237) false).map Grid.toRows)
def box27686_24_gram1881_left : Option (Grid 12) := box27686_24_gram1881_leftRows.map Grid.ofRows
theorem box27686_24_gram1881_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1881_run0 0 0 3 7 (54727129396237) false = box27686_24_gram1881_left := by decide +kernel

def box27686_24_gram1881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1881_run0 0 0 3 7 (54727129396237) true).map Grid.toRows)
def box27686_24_gram1881_right : Option (Grid 12) := box27686_24_gram1881_rightRows.map Grid.ofRows
theorem box27686_24_gram1881_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1881_run0 0 0 3 7 (54727129396237) true = box27686_24_gram1881_right := by decide +kernel

theorem box27686_24_gram1915_run : box27686_24_gram1471_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1471_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1471_right

def box27686_24_gram1915_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1471_right 0 0 1 7 (-72042579107137) false).map Grid.toRows)
def box27686_24_gram1915_left : Option (Grid 12) := box27686_24_gram1915_leftRows.map Grid.ofRows
theorem box27686_24_gram1915_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1471_right 0 0 1 7 (-72042579107137) false = box27686_24_gram1915_left := by decide +kernel

def box27686_24_gram1915_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1471_right 0 0 1 7 (-72042579107137) true).map Grid.toRows)
def box27686_24_gram1915_right : Option (Grid 12) := box27686_24_gram1915_rightRows.map Grid.ofRows
theorem box27686_24_gram1915_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1471_right 0 0 1 7 (-72042579107137) true = box27686_24_gram1915_right := by decide +kernel

def box27686_24_gram1916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1915_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
def box27686_24_gram1916_run0 : Option (Grid 12) := box27686_24_gram1916_run0Rows.map Grid.ofRows
theorem box27686_24_gram1916_run0_eq : (box27686_24_gram1915_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_24_gram1916_run0 := by decide +kernel

theorem box27686_24_gram1916_run : box27686_24_gram1915_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_24_gram1916_run0 :=
  box27686_24_gram1916_run0_eq

def box27686_24_gram1916_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1916_run0 0 0 1 10 (162951414352494) false).map Grid.toRows)
def box27686_24_gram1916_left : Option (Grid 12) := box27686_24_gram1916_leftRows.map Grid.ofRows
theorem box27686_24_gram1916_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1916_run0 0 0 1 10 (162951414352494) false = box27686_24_gram1916_left := by decide +kernel

def box27686_24_gram1916_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1916_run0 0 0 1 10 (162951414352494) true).map Grid.toRows)
def box27686_24_gram1916_right : Option (Grid 12) := box27686_24_gram1916_rightRows.map Grid.ofRows
theorem box27686_24_gram1916_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1916_run0 0 0 1 10 (162951414352494) true = box27686_24_gram1916_right := by decide +kernel

def box27686_24_gram1917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1916_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_24_gram1917_run0 : Option (Grid 12) := box27686_24_gram1917_run0Rows.map Grid.ofRows
theorem box27686_24_gram1917_run0_eq : (box27686_24_gram1916_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_24_gram1917_run0 := by decide +kernel

theorem box27686_24_gram1917_run : box27686_24_gram1916_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_24_gram1917_run0 :=
  box27686_24_gram1917_run0_eq

def box27686_24_gram1917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1917_run0 0 0 3 7 (90191445375991) false).map Grid.toRows)
def box27686_24_gram1917_left : Option (Grid 12) := box27686_24_gram1917_leftRows.map Grid.ofRows
theorem box27686_24_gram1917_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1917_run0 0 0 3 7 (90191445375991) false = box27686_24_gram1917_left := by decide +kernel

def box27686_24_gram1917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1917_run0 0 0 3 7 (90191445375991) true).map Grid.toRows)
def box27686_24_gram1917_right : Option (Grid 12) := box27686_24_gram1917_rightRows.map Grid.ofRows
theorem box27686_24_gram1917_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1917_run0 0 0 3 7 (90191445375991) true = box27686_24_gram1917_right := by decide +kernel

theorem box27686_24_gram1918_run : box27686_24_gram1917_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1917_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1917_left

def box27686_24_gram1918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1917_left 0 0 1 7 (-94769787918477) false).map Grid.toRows)
def box27686_24_gram1918_left : Option (Grid 12) := box27686_24_gram1918_leftRows.map Grid.ofRows
theorem box27686_24_gram1918_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1917_left 0 0 1 7 (-94769787918477) false = box27686_24_gram1918_left := by decide +kernel

def box27686_24_gram1918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1917_left 0 0 1 7 (-94769787918477) true).map Grid.toRows)
def box27686_24_gram1918_right : Option (Grid 12) := box27686_24_gram1918_rightRows.map Grid.ofRows
theorem box27686_24_gram1918_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1917_left 0 0 1 7 (-94769787918477) true = box27686_24_gram1918_right := by decide +kernel

def box27686_24_gram1922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1918_right.bind (run row27686Orientation.signs 3 0x954154714371))).map Grid.toRows)
def box27686_24_gram1922_run0 : Option (Grid 12) := box27686_24_gram1922_run0Rows.map Grid.ofRows
theorem box27686_24_gram1922_run0_eq : (box27686_24_gram1918_right.bind (run row27686Orientation.signs 3 0x954154714371)) = box27686_24_gram1922_run0 := by decide +kernel

theorem box27686_24_gram1922_run : box27686_24_gram1918_right.bind (run row27686Orientation.signs 3 0x954154714371) = box27686_24_gram1922_run0 :=
  box27686_24_gram1922_run0_eq

def box27686_24_gram1922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1922_run0 0 0 1 10 (140224205541154) false).map Grid.toRows)
def box27686_24_gram1922_left : Option (Grid 12) := box27686_24_gram1922_leftRows.map Grid.ofRows
theorem box27686_24_gram1922_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1922_run0 0 0 1 10 (140224205541154) false = box27686_24_gram1922_left := by decide +kernel

def box27686_24_gram1922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1922_run0 0 0 1 10 (140224205541154) true).map Grid.toRows)
def box27686_24_gram1922_right : Option (Grid 12) := box27686_24_gram1922_rightRows.map Grid.ofRows
theorem box27686_24_gram1922_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1922_run0 0 0 1 10 (140224205541154) true = box27686_24_gram1922_right := by decide +kernel

theorem box27686_24_gram1973_run : box27686_24_gram1915_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1915_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1915_right

def box27686_24_gram1973_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1915_right 0 0 1 10 (162951414352494) false).map Grid.toRows)
def box27686_24_gram1973_left : Option (Grid 12) := box27686_24_gram1973_leftRows.map Grid.ofRows
theorem box27686_24_gram1973_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1915_right 0 0 1 10 (162951414352494) false = box27686_24_gram1973_left := by decide +kernel

def box27686_24_gram1973_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1915_right 0 0 1 10 (162951414352494) true).map Grid.toRows)
def box27686_24_gram1973_right : Option (Grid 12) := box27686_24_gram1973_rightRows.map Grid.ofRows
theorem box27686_24_gram1973_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1915_right 0 0 1 10 (162951414352494) true = box27686_24_gram1973_right := by decide +kernel

theorem box27686_24_gram1974_run : box27686_24_gram1973_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1973_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1973_left

def box27686_24_gram1974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1973_left 0 0 3 7 (90191445375991) false).map Grid.toRows)
def box27686_24_gram1974_left : Option (Grid 12) := box27686_24_gram1974_leftRows.map Grid.ofRows
theorem box27686_24_gram1974_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1973_left 0 0 3 7 (90191445375991) false = box27686_24_gram1974_left := by decide +kernel

def box27686_24_gram1974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1973_left 0 0 3 7 (90191445375991) true).map Grid.toRows)
def box27686_24_gram1974_right : Option (Grid 12) := box27686_24_gram1974_rightRows.map Grid.ofRows
theorem box27686_24_gram1974_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1973_left 0 0 3 7 (90191445375991) true = box27686_24_gram1974_right := by decide +kernel

theorem box27686_24_gram1975_run : box27686_24_gram1974_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1974_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1974_left

def box27686_24_gram1975_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1974_left 0 0 1 7 (-49315370295798) false).map Grid.toRows)
def box27686_24_gram1975_left : Option (Grid 12) := box27686_24_gram1975_leftRows.map Grid.ofRows
theorem box27686_24_gram1975_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1974_left 0 0 1 7 (-49315370295798) false = box27686_24_gram1975_left := by decide +kernel

def box27686_24_gram1975_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1974_left 0 0 1 7 (-49315370295798) true).map Grid.toRows)
def box27686_24_gram1975_right : Option (Grid 12) := box27686_24_gram1975_rightRows.map Grid.ofRows
theorem box27686_24_gram1975_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1974_left 0 0 1 7 (-49315370295798) true = box27686_24_gram1975_right := by decide +kernel

theorem box27686_24_gram1976_run : box27686_24_gram1975_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1975_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1975_left

def box27686_24_gram1976_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1975_left 0 0 1 10 (140224205541154) false).map Grid.toRows)
def box27686_24_gram1976_left : Option (Grid 12) := box27686_24_gram1976_leftRows.map Grid.ofRows
theorem box27686_24_gram1976_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1975_left 0 0 1 10 (140224205541154) false = box27686_24_gram1976_left := by decide +kernel

def box27686_24_gram1976_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1975_left 0 0 1 10 (140224205541154) true).map Grid.toRows)
def box27686_24_gram1976_right : Option (Grid 12) := box27686_24_gram1976_rightRows.map Grid.ofRows
theorem box27686_24_gram1976_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1975_left 0 0 1 10 (140224205541154) true = box27686_24_gram1976_right := by decide +kernel

def box27686_24_gram1977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1976_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_24_gram1977_run0 : Option (Grid 12) := box27686_24_gram1977_run0Rows.map Grid.ofRows
theorem box27686_24_gram1977_run0_eq : (box27686_24_gram1976_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_24_gram1977_run0 := by decide +kernel

theorem box27686_24_gram1977_run : box27686_24_gram1976_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_24_gram1977_run0 :=
  box27686_24_gram1977_run0_eq

def box27686_24_gram1977_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1977_run0 0 0 3 7 (78370006716073) false).map Grid.toRows)
def box27686_24_gram1977_left : Option (Grid 12) := box27686_24_gram1977_leftRows.map Grid.ofRows
theorem box27686_24_gram1977_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1977_run0 0 0 3 7 (78370006716073) false = box27686_24_gram1977_left := by decide +kernel

def box27686_24_gram1977_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1977_run0 0 0 3 7 (78370006716073) true).map Grid.toRows)
def box27686_24_gram1977_right : Option (Grid 12) := box27686_24_gram1977_rightRows.map Grid.ofRows
theorem box27686_24_gram1977_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1977_run0 0 0 3 7 (78370006716073) true = box27686_24_gram1977_right := by decide +kernel

theorem box27686_24_gram2016_run : box27686_24_gram1976_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1976_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1976_right

def box27686_24_gram2016_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1976_right 0 0 3 7 (78370006716073) false).map Grid.toRows)
def box27686_24_gram2016_left : Option (Grid 12) := box27686_24_gram2016_leftRows.map Grid.ofRows
theorem box27686_24_gram2016_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1976_right 0 0 3 7 (78370006716073) false = box27686_24_gram2016_left := by decide +kernel

def box27686_24_gram2016_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1976_right 0 0 3 7 (78370006716073) true).map Grid.toRows)
def box27686_24_gram2016_right : Option (Grid 12) := box27686_24_gram2016_rightRows.map Grid.ofRows
theorem box27686_24_gram2016_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1976_right 0 0 3 7 (78370006716073) true = box27686_24_gram2016_right := by decide +kernel

def box27686_24_gram2045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1975_right.bind (run row27686Orientation.signs 3 0x3270a0727031))).map Grid.toRows)
def box27686_24_gram2045_run0 : Option (Grid 12) := box27686_24_gram2045_run0Rows.map Grid.ofRows
theorem box27686_24_gram2045_run0_eq : (box27686_24_gram1975_right.bind (run row27686Orientation.signs 3 0x3270a0727031)) = box27686_24_gram2045_run0 := by decide +kernel

theorem box27686_24_gram2045_run : box27686_24_gram1975_right.bind (run row27686Orientation.signs 3 0x3270a0727031) = box27686_24_gram2045_run0 :=
  box27686_24_gram2045_run0_eq

def box27686_24_gram2045_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2045_run0 0 0 1 10 (140224205541154) false).map Grid.toRows)
def box27686_24_gram2045_left : Option (Grid 12) := box27686_24_gram2045_leftRows.map Grid.ofRows
theorem box27686_24_gram2045_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2045_run0 0 0 1 10 (140224205541154) false = box27686_24_gram2045_left := by decide +kernel

def box27686_24_gram2045_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2045_run0 0 0 1 10 (140224205541154) true).map Grid.toRows)
def box27686_24_gram2045_right : Option (Grid 12) := box27686_24_gram2045_rightRows.map Grid.ofRows
theorem box27686_24_gram2045_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2045_run0 0 0 1 10 (140224205541154) true = box27686_24_gram2045_right := by decide +kernel

def box27686_24_gram2046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2045_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_24_gram2046_run0 : Option (Grid 12) := box27686_24_gram2046_run0Rows.map Grid.ofRows
theorem box27686_24_gram2046_run0_eq : (box27686_24_gram2045_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_24_gram2046_run0 := by decide +kernel

theorem box27686_24_gram2046_run : box27686_24_gram2045_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_24_gram2046_run0 :=
  box27686_24_gram2046_run0_eq

def box27686_24_gram2046_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2046_run0 0 0 3 7 (78370006716073) false).map Grid.toRows)
def box27686_24_gram2046_left : Option (Grid 12) := box27686_24_gram2046_leftRows.map Grid.ofRows
theorem box27686_24_gram2046_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2046_run0 0 0 3 7 (78370006716073) false = box27686_24_gram2046_left := by decide +kernel

def box27686_24_gram2046_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2046_run0 0 0 3 7 (78370006716073) true).map Grid.toRows)
def box27686_24_gram2046_right : Option (Grid 12) := box27686_24_gram2046_rightRows.map Grid.ofRows
theorem box27686_24_gram2046_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2046_run0 0 0 3 7 (78370006716073) true = box27686_24_gram2046_right := by decide +kernel

theorem box27686_24_gram2084_run : box27686_24_gram1974_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1974_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1974_right

def box27686_24_gram2084_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1974_right 0 0 1 7 (-49315370295798) false).map Grid.toRows)
def box27686_24_gram2084_left : Option (Grid 12) := box27686_24_gram2084_leftRows.map Grid.ofRows
theorem box27686_24_gram2084_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1974_right 0 0 1 7 (-49315370295798) false = box27686_24_gram2084_left := by decide +kernel

def box27686_24_gram2084_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1974_right 0 0 1 7 (-49315370295798) true).map Grid.toRows)
def box27686_24_gram2084_right : Option (Grid 12) := box27686_24_gram2084_rightRows.map Grid.ofRows
theorem box27686_24_gram2084_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1974_right 0 0 1 7 (-49315370295798) true = box27686_24_gram2084_right := by decide +kernel

theorem box27686_24_gram2085_run : box27686_24_gram2084_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram2084_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram2084_left

def box27686_24_gram2085_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2084_left 0 0 1 10 (140224205541154) false).map Grid.toRows)
def box27686_24_gram2085_left : Option (Grid 12) := box27686_24_gram2085_leftRows.map Grid.ofRows
theorem box27686_24_gram2085_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2084_left 0 0 1 10 (140224205541154) false = box27686_24_gram2085_left := by decide +kernel

def box27686_24_gram2085_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2084_left 0 0 1 10 (140224205541154) true).map Grid.toRows)
def box27686_24_gram2085_right : Option (Grid 12) := box27686_24_gram2085_rightRows.map Grid.ofRows
theorem box27686_24_gram2085_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2084_left 0 0 1 10 (140224205541154) true = box27686_24_gram2085_right := by decide +kernel

def box27686_24_gram2086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2085_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_24_gram2086_run0 : Option (Grid 12) := box27686_24_gram2086_run0Rows.map Grid.ofRows
theorem box27686_24_gram2086_run0_eq : (box27686_24_gram2085_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_24_gram2086_run0 := by decide +kernel

theorem box27686_24_gram2086_run : box27686_24_gram2085_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_24_gram2086_run0 :=
  box27686_24_gram2086_run0_eq

def box27686_24_gram2086_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2086_run0 0 0 3 7 (102012884035909) false).map Grid.toRows)
def box27686_24_gram2086_left : Option (Grid 12) := box27686_24_gram2086_leftRows.map Grid.ofRows
theorem box27686_24_gram2086_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2086_run0 0 0 3 7 (102012884035909) false = box27686_24_gram2086_left := by decide +kernel

def box27686_24_gram2086_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2086_run0 0 0 3 7 (102012884035909) true).map Grid.toRows)
def box27686_24_gram2086_right : Option (Grid 12) := box27686_24_gram2086_rightRows.map Grid.ofRows
theorem box27686_24_gram2086_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2086_run0 0 0 3 7 (102012884035909) true = box27686_24_gram2086_right := by decide +kernel

def box27686_24_gram2154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram834_right.bind (run row27686Orientation.signs 4 0x9230321021303271))).map Grid.toRows)
def box27686_24_gram2154_run0 : Option (Grid 12) := box27686_24_gram2154_run0Rows.map Grid.ofRows
theorem box27686_24_gram2154_run0_eq : (box27686_24_gram834_right.bind (run row27686Orientation.signs 4 0x9230321021303271)) = box27686_24_gram2154_run0 := by decide +kernel

theorem box27686_24_gram2154_run : box27686_24_gram834_right.bind (run row27686Orientation.signs 4 0x9230321021303271) = box27686_24_gram2154_run0 :=
  box27686_24_gram2154_run0_eq

def box27686_24_gram2154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2154_run0 0 0 1 10 (117496996729815) false).map Grid.toRows)
def box27686_24_gram2154_left : Option (Grid 12) := box27686_24_gram2154_leftRows.map Grid.ofRows
theorem box27686_24_gram2154_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2154_run0 0 0 1 10 (117496996729815) false = box27686_24_gram2154_left := by decide +kernel

def box27686_24_gram2154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2154_run0 0 0 1 10 (117496996729815) true).map Grid.toRows)
def box27686_24_gram2154_right : Option (Grid 12) := box27686_24_gram2154_rightRows.map Grid.ofRows
theorem box27686_24_gram2154_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2154_run0 0 0 1 10 (117496996729815) true = box27686_24_gram2154_right := by decide +kernel

theorem box27686_24_gram2155_run : box27686_24_gram2154_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram2154_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram2154_left

def box27686_24_gram2155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2154_left 0 0 1 7 (-80764113222508) false).map Grid.toRows)
def box27686_24_gram2155_left : Option (Grid 12) := box27686_24_gram2155_leftRows.map Grid.ofRows
theorem box27686_24_gram2155_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2154_left 0 0 1 7 (-80764113222508) false = box27686_24_gram2155_left := by decide +kernel

def box27686_24_gram2155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2154_left 0 0 1 7 (-80764113222508) true).map Grid.toRows)
def box27686_24_gram2155_right : Option (Grid 12) := box27686_24_gram2155_rightRows.map Grid.ofRows
theorem box27686_24_gram2155_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2154_left 0 0 1 7 (-80764113222508) true = box27686_24_gram2155_right := by decide +kernel

theorem box27686_24_gram2157_run : box27686_24_gram2155_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram2155_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram2155_right

def box27686_24_gram2157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2155_right 0 0 3 7 (161120077335500) false).map Grid.toRows)
def box27686_24_gram2157_left : Option (Grid 12) := box27686_24_gram2157_leftRows.map Grid.ofRows
theorem box27686_24_gram2157_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2155_right 0 0 3 7 (161120077335500) false = box27686_24_gram2157_left := by decide +kernel

def box27686_24_gram2157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2155_right 0 0 3 7 (161120077335500) true).map Grid.toRows)
def box27686_24_gram2157_right : Option (Grid 12) := box27686_24_gram2157_rightRows.map Grid.ofRows
theorem box27686_24_gram2157_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2155_right 0 0 3 7 (161120077335500) true = box27686_24_gram2157_right := by decide +kernel

theorem box27686_24_gram2158_run : box27686_24_gram2157_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram2157_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram2157_left

def box27686_24_gram2158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2157_left 0 0 1 10 (72042579107136) false).map Grid.toRows)
def box27686_24_gram2158_left : Option (Grid 12) := box27686_24_gram2158_leftRows.map Grid.ofRows
theorem box27686_24_gram2158_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2157_left 0 0 1 10 (72042579107136) false = box27686_24_gram2158_left := by decide +kernel

def box27686_24_gram2158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2157_left 0 0 1 10 (72042579107136) true).map Grid.toRows)
def box27686_24_gram2158_right : Option (Grid 12) := box27686_24_gram2158_rightRows.map Grid.ofRows
theorem box27686_24_gram2158_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2157_left 0 0 1 10 (72042579107136) true = box27686_24_gram2158_right := by decide +kernel

def box27686_24_gram2170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2158_right.bind (run row27686Orientation.signs 1 0xa381))).map Grid.toRows)
def box27686_24_gram2170_run0 : Option (Grid 12) := box27686_24_gram2170_run0Rows.map Grid.ofRows
theorem box27686_24_gram2170_run0_eq : (box27686_24_gram2158_right.bind (run row27686Orientation.signs 1 0xa381)) = box27686_24_gram2170_run0 := by decide +kernel

theorem box27686_24_gram2170_run : box27686_24_gram2158_right.bind (run row27686Orientation.signs 1 0xa381) = box27686_24_gram2170_run0 :=
  box27686_24_gram2170_run0_eq

def box27686_24_gram2170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2170_run0 0 0 1 7 (-53676137353483) false).map Grid.toRows)
def box27686_24_gram2170_left : Option (Grid 12) := box27686_24_gram2170_leftRows.map Grid.ofRows
theorem box27686_24_gram2170_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2170_run0 0 0 1 7 (-53676137353483) false = box27686_24_gram2170_left := by decide +kernel

def box27686_24_gram2170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2170_run0 0 0 1 7 (-53676137353483) true).map Grid.toRows)
def box27686_24_gram2170_right : Option (Grid 12) := box27686_24_gram2170_rightRows.map Grid.ofRows
theorem box27686_24_gram2170_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2170_run0 0 0 1 7 (-53676137353483) true = box27686_24_gram2170_right := by decide +kernel

theorem box27686_24_gram2176_run : box27686_24_gram2170_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram2170_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram2170_right

def box27686_24_gram2176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2170_right 0 0 3 7 (137477200015664) false).map Grid.toRows)
def box27686_24_gram2176_left : Option (Grid 12) := box27686_24_gram2176_leftRows.map Grid.ofRows
theorem box27686_24_gram2176_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2170_right 0 0 3 7 (137477200015664) false = box27686_24_gram2176_left := by decide +kernel

def box27686_24_gram2176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2170_right 0 0 3 7 (137477200015664) true).map Grid.toRows)
def box27686_24_gram2176_right : Option (Grid 12) := box27686_24_gram2176_rightRows.map Grid.ofRows
theorem box27686_24_gram2176_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2170_right 0 0 3 7 (137477200015664) true = box27686_24_gram2176_right := by decide +kernel

def box27686_24_gram2177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2176_left.bind (run row27686Orientation.signs 2 0xa2737031))).map Grid.toRows)
def box27686_24_gram2177_run0 : Option (Grid 12) := box27686_24_gram2177_run0Rows.map Grid.ofRows
theorem box27686_24_gram2177_run0_eq : (box27686_24_gram2176_left.bind (run row27686Orientation.signs 2 0xa2737031)) = box27686_24_gram2177_run0 := by decide +kernel

theorem box27686_24_gram2177_run : box27686_24_gram2176_left.bind (run row27686Orientation.signs 2 0xa2737031) = box27686_24_gram2177_run0 :=
  box27686_24_gram2177_run0_eq

def box27686_24_gram2177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2177_run0 0 0 1 10 (94769787918475) false).map Grid.toRows)
def box27686_24_gram2177_left : Option (Grid 12) := box27686_24_gram2177_leftRows.map Grid.ofRows
theorem box27686_24_gram2177_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2177_run0 0 0 1 10 (94769787918475) false = box27686_24_gram2177_left := by decide +kernel

def box27686_24_gram2177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2177_run0 0 0 1 10 (94769787918475) true).map Grid.toRows)
def box27686_24_gram2177_right : Option (Grid 12) := box27686_24_gram2177_rightRows.map Grid.ofRows
theorem box27686_24_gram2177_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2177_run0 0 0 1 10 (94769787918475) true = box27686_24_gram2177_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
