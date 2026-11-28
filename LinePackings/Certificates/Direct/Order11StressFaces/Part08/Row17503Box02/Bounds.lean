module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17503_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17503Pattern row17503Cuts (195077464062342, 195507329128337)))).map Grid.toRows)
def box17503_2_start : Option (Grid 11) := box17503_2_startRows.map Grid.ofRows
theorem box17503_2_start_eq : (some (angleStart row17503Pattern row17503Cuts (195077464062342, 195507329128337))) = box17503_2_start := by decide +kernel

def box17503_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_start.bind (run row17503Orientation.signs 8 0x61202130321021303210213032102130321040312130))).map Grid.toRows)
def box17503_2_gram0_run0 : Option (Grid 11) := box17503_2_gram0_run0Rows.map Grid.ofRows
theorem box17503_2_gram0_run0_eq : (box17503_2_start.bind (run row17503Orientation.signs 8 0x61202130321021303210213032102130321040312130)) = box17503_2_gram0_run0 := by decide +kernel

def box17503_2_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram0_run0.bind (run row17503Orientation.signs 3 0x612021303210))).map Grid.toRows)
def box17503_2_gram0_run8 : Option (Grid 11) := box17503_2_gram0_run8Rows.map Grid.ofRows
theorem box17503_2_gram0_run8_eq : (box17503_2_gram0_run0.bind (run row17503Orientation.signs 3 0x612021303210)) = box17503_2_gram0_run8 := by decide +kernel

theorem box17503_2_gram0_run : box17503_2_start.bind (run row17503Orientation.signs 11 0x61202130321021303210213032102130321040312130) = box17503_2_gram0_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x61202130321021303210213032102130321040312130 box17503_2_gram0_run0_eq (box17503_2_gram0_run8_eq)

def box17503_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram0_run8 0 0 1 10 (92215466141150) false).map Grid.toRows)
def box17503_2_gram0_left : Option (Grid 11) := box17503_2_gram0_leftRows.map Grid.ofRows
theorem box17503_2_gram0_left_eq : splitChild? row17503Orientation.signs box17503_2_gram0_run8 0 0 1 10 (92215466141150) false = box17503_2_gram0_left := by decide +kernel

def box17503_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram0_run8 0 0 1 10 (92215466141150) true).map Grid.toRows)
def box17503_2_gram0_right : Option (Grid 11) := box17503_2_gram0_rightRows.map Grid.ofRows
theorem box17503_2_gram0_right_eq : splitChild? row17503Orientation.signs box17503_2_gram0_run8 0 0 1 10 (92215466141150) true = box17503_2_gram0_right := by decide +kernel

theorem box17503_2_gram1_run : box17503_2_gram0_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram0_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram0_left

def box17503_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram0_left 0 0 8 10 (-92215466141151) false).map Grid.toRows)
def box17503_2_gram1_left : Option (Grid 11) := box17503_2_gram1_leftRows.map Grid.ofRows
theorem box17503_2_gram1_left_eq : splitChild? row17503Orientation.signs box17503_2_gram0_left 0 0 8 10 (-92215466141151) false = box17503_2_gram1_left := by decide +kernel

def box17503_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram0_left 0 0 8 10 (-92215466141151) true).map Grid.toRows)
def box17503_2_gram1_right : Option (Grid 11) := box17503_2_gram1_rightRows.map Grid.ofRows
theorem box17503_2_gram1_right_eq : splitChild? row17503Orientation.signs box17503_2_gram0_left 0 0 8 10 (-92215466141151) true = box17503_2_gram1_right := by decide +kernel

def box17503_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
def box17503_2_gram2_run0 : Option (Grid 11) := box17503_2_gram2_run0Rows.map Grid.ofRows
theorem box17503_2_gram2_run0_eq : (box17503_2_gram1_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_2_gram2_run0 := by decide +kernel

theorem box17503_2_gram2_run : box17503_2_gram1_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_2_gram2_run0 :=
  box17503_2_gram2_run0_eq

def box17503_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram2_run0 0 0 1 8 (95603459572557) false).map Grid.toRows)
def box17503_2_gram2_left : Option (Grid 11) := box17503_2_gram2_leftRows.map Grid.ofRows
theorem box17503_2_gram2_left_eq : splitChild? row17503Orientation.signs box17503_2_gram2_run0 0 0 1 8 (95603459572557) false = box17503_2_gram2_left := by decide +kernel

def box17503_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram2_run0 0 0 1 8 (95603459572557) true).map Grid.toRows)
def box17503_2_gram2_right : Option (Grid 11) := box17503_2_gram2_rightRows.map Grid.ofRows
theorem box17503_2_gram2_right_eq : splitChild? row17503Orientation.signs box17503_2_gram2_run0 0 0 1 8 (95603459572557) true = box17503_2_gram2_right := by decide +kernel

theorem box17503_2_gram24_run : box17503_2_gram2_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram2_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram2_right

def box17503_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram2_right 0 0 1 10 (40569534647557) false).map Grid.toRows)
def box17503_2_gram24_left : Option (Grid 11) := box17503_2_gram24_leftRows.map Grid.ofRows
theorem box17503_2_gram24_left_eq : splitChild? row17503Orientation.signs box17503_2_gram2_right 0 0 1 10 (40569534647557) false = box17503_2_gram24_left := by decide +kernel

def box17503_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram2_right 0 0 1 10 (40569534647557) true).map Grid.toRows)
def box17503_2_gram24_right : Option (Grid 11) := box17503_2_gram24_rightRows.map Grid.ofRows
theorem box17503_2_gram24_right_eq : splitChild? row17503Orientation.signs box17503_2_gram2_right 0 0 1 10 (40569534647557) true = box17503_2_gram24_right := by decide +kernel

theorem box17503_2_gram74_run : box17503_2_gram24_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram24_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram24_right

def box17503_2_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram24_right 0 0 8 10 (-143861397634744) false).map Grid.toRows)
def box17503_2_gram74_left : Option (Grid 11) := box17503_2_gram74_leftRows.map Grid.ofRows
theorem box17503_2_gram74_left_eq : splitChild? row17503Orientation.signs box17503_2_gram24_right 0 0 8 10 (-143861397634744) false = box17503_2_gram74_left := by decide +kernel

def box17503_2_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram24_right 0 0 8 10 (-143861397634744) true).map Grid.toRows)
def box17503_2_gram74_right : Option (Grid 11) := box17503_2_gram74_rightRows.map Grid.ofRows
theorem box17503_2_gram74_right_eq : splitChild? row17503Orientation.signs box17503_2_gram24_right 0 0 8 10 (-143861397634744) true = box17503_2_gram74_right := by decide +kernel

def box17503_2_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram74_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a28584a582a5))).map Grid.toRows)
def box17503_2_gram75_run0 : Option (Grid 11) := box17503_2_gram75_run0Rows.map Grid.ofRows
theorem box17503_2_gram75_run0_eq : (box17503_2_gram74_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a28584a582a5)) = box17503_2_gram75_run0 := by decide +kernel

def box17503_2_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram75_run0.bind (run row17503Orientation.signs 3 0xa28582a5a285))).map Grid.toRows)
def box17503_2_gram75_run8 : Option (Grid 11) := box17503_2_gram75_run8Rows.map Grid.ofRows
theorem box17503_2_gram75_run8_eq : (box17503_2_gram75_run0.bind (run row17503Orientation.signs 3 0xa28582a5a285)) = box17503_2_gram75_run8 := by decide +kernel

theorem box17503_2_gram75_run : box17503_2_gram74_left.bind (run row17503Orientation.signs 11 0xa28582a5a28582a5a28582a5a28582a5a28584a582a5) = box17503_2_gram75_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28582a5a28582a5a28582a5a28582a5a28584a582a5 box17503_2_gram75_run0_eq (box17503_2_gram75_run8_eq)

def box17503_2_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram75_run8 0 0 1 8 (145555394350447) false).map Grid.toRows)
def box17503_2_gram75_left : Option (Grid 11) := box17503_2_gram75_leftRows.map Grid.ofRows
theorem box17503_2_gram75_left_eq : splitChild? row17503Orientation.signs box17503_2_gram75_run8 0 0 1 8 (145555394350447) false = box17503_2_gram75_left := by decide +kernel

def box17503_2_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram75_run8 0 0 1 8 (145555394350447) true).map Grid.toRows)
def box17503_2_gram75_right : Option (Grid 11) := box17503_2_gram75_rightRows.map Grid.ofRows
theorem box17503_2_gram75_right_eq : splitChild? row17503Orientation.signs box17503_2_gram75_run8 0 0 1 8 (145555394350447) true = box17503_2_gram75_right := by decide +kernel

theorem box17503_2_gram146_run : box17503_2_gram74_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram74_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram74_right

def box17503_2_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram74_right 0 0 1 8 (145555394350447) false).map Grid.toRows)
def box17503_2_gram146_left : Option (Grid 11) := box17503_2_gram146_leftRows.map Grid.ofRows
theorem box17503_2_gram146_left_eq : splitChild? row17503Orientation.signs box17503_2_gram74_right 0 0 1 8 (145555394350447) false = box17503_2_gram146_left := by decide +kernel

def box17503_2_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram74_right 0 0 1 8 (145555394350447) true).map Grid.toRows)
def box17503_2_gram146_right : Option (Grid 11) := box17503_2_gram146_rightRows.map Grid.ofRows
theorem box17503_2_gram146_right_eq : splitChild? row17503Orientation.signs box17503_2_gram74_right 0 0 1 8 (145555394350447) true = box17503_2_gram146_right := by decide +kernel

def box17503_2_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram146_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_2_gram162_run0 : Option (Grid 11) := box17503_2_gram162_run0Rows.map Grid.ofRows
theorem box17503_2_gram162_run0_eq : (box17503_2_gram146_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_2_gram162_run0 := by decide +kernel

theorem box17503_2_gram162_run : box17503_2_gram146_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_2_gram162_run0 :=
  box17503_2_gram162_run0_eq

def box17503_2_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram162_run0 0 0 1 10 (66392500394353) false).map Grid.toRows)
def box17503_2_gram162_left : Option (Grid 11) := box17503_2_gram162_leftRows.map Grid.ofRows
theorem box17503_2_gram162_left_eq : splitChild? row17503Orientation.signs box17503_2_gram162_run0 0 0 1 10 (66392500394353) false = box17503_2_gram162_left := by decide +kernel

def box17503_2_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram162_run0 0 0 1 10 (66392500394353) true).map Grid.toRows)
def box17503_2_gram162_right : Option (Grid 11) := box17503_2_gram162_rightRows.map Grid.ofRows
theorem box17503_2_gram162_right_eq : splitChild? row17503Orientation.signs box17503_2_gram162_run0 0 0 1 10 (66392500394353) true = box17503_2_gram162_right := by decide +kernel

def box17503_2_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram162_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
def box17503_2_gram188_run0 : Option (Grid 11) := box17503_2_gram188_run0Rows.map Grid.ofRows
theorem box17503_2_gram188_run0_eq : (box17503_2_gram162_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_2_gram188_run0 := by decide +kernel

theorem box17503_2_gram188_run : box17503_2_gram162_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_2_gram188_run0 :=
  box17503_2_gram188_run0_eq

def box17503_2_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram188_run0 0 0 8 10 (-118038431887948) false).map Grid.toRows)
def box17503_2_gram188_left : Option (Grid 11) := box17503_2_gram188_leftRows.map Grid.ofRows
theorem box17503_2_gram188_left_eq : splitChild? row17503Orientation.signs box17503_2_gram188_run0 0 0 8 10 (-118038431887948) false = box17503_2_gram188_left := by decide +kernel

def box17503_2_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram188_run0 0 0 8 10 (-118038431887948) true).map Grid.toRows)
def box17503_2_gram188_right : Option (Grid 11) := box17503_2_gram188_rightRows.map Grid.ofRows
theorem box17503_2_gram188_right_eq : splitChild? row17503Orientation.signs box17503_2_gram188_run0 0 0 8 10 (-118038431887948) true = box17503_2_gram188_right := by decide +kernel

def box17503_2_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_2_gram280_run0 : Option (Grid 11) := box17503_2_gram280_run0Rows.map Grid.ofRows
theorem box17503_2_gram280_run0_eq : (box17503_2_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_2_gram280_run0 := by decide +kernel

theorem box17503_2_gram280_run : box17503_2_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_2_gram280_run0 :=
  box17503_2_gram280_run0_eq

def box17503_2_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram280_run0 0 0 8 10 (-92215466141151) false).map Grid.toRows)
def box17503_2_gram280_left : Option (Grid 11) := box17503_2_gram280_leftRows.map Grid.ofRows
theorem box17503_2_gram280_left_eq : splitChild? row17503Orientation.signs box17503_2_gram280_run0 0 0 8 10 (-92215466141151) false = box17503_2_gram280_left := by decide +kernel

def box17503_2_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram280_run0 0 0 8 10 (-92215466141151) true).map Grid.toRows)
def box17503_2_gram280_right : Option (Grid 11) := box17503_2_gram280_rightRows.map Grid.ofRows
theorem box17503_2_gram280_right_eq : splitChild? row17503Orientation.signs box17503_2_gram280_run0 0 0 8 10 (-92215466141151) true = box17503_2_gram280_right := by decide +kernel

def box17503_2_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram280_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
def box17503_2_gram281_run0 : Option (Grid 11) := box17503_2_gram281_run0Rows.map Grid.ofRows
theorem box17503_2_gram281_run0_eq : (box17503_2_gram280_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_2_gram281_run0 := by decide +kernel

theorem box17503_2_gram281_run : box17503_2_gram280_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_2_gram281_run0 :=
  box17503_2_gram281_run0_eq

def box17503_2_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram281_run0 0 0 1 8 (95603459572557) false).map Grid.toRows)
def box17503_2_gram281_left : Option (Grid 11) := box17503_2_gram281_leftRows.map Grid.ofRows
theorem box17503_2_gram281_left_eq : splitChild? row17503Orientation.signs box17503_2_gram281_run0 0 0 1 8 (95603459572557) false = box17503_2_gram281_left := by decide +kernel

def box17503_2_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram281_run0 0 0 1 8 (95603459572557) true).map Grid.toRows)
def box17503_2_gram281_right : Option (Grid 11) := box17503_2_gram281_rightRows.map Grid.ofRows
theorem box17503_2_gram281_right_eq : splitChild? row17503Orientation.signs box17503_2_gram281_run0 0 0 1 8 (95603459572557) true = box17503_2_gram281_right := by decide +kernel

theorem box17503_2_gram282_run : box17503_2_gram281_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram281_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram281_left

def box17503_2_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram281_left 0 0 1 10 (143861397634743) false).map Grid.toRows)
def box17503_2_gram282_left : Option (Grid 11) := box17503_2_gram282_leftRows.map Grid.ofRows
theorem box17503_2_gram282_left_eq : splitChild? row17503Orientation.signs box17503_2_gram281_left 0 0 1 10 (143861397634743) false = box17503_2_gram282_left := by decide +kernel

def box17503_2_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram281_left 0 0 1 10 (143861397634743) true).map Grid.toRows)
def box17503_2_gram282_right : Option (Grid 11) := box17503_2_gram282_rightRows.map Grid.ofRows
theorem box17503_2_gram282_right_eq : splitChild? row17503Orientation.signs box17503_2_gram281_left 0 0 1 10 (143861397634743) true = box17503_2_gram282_right := by decide +kernel

def box17503_2_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram282_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_2_gram326_run0 : Option (Grid 11) := box17503_2_gram326_run0Rows.map Grid.ofRows
theorem box17503_2_gram326_run0_eq : (box17503_2_gram282_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_2_gram326_run0 := by decide +kernel

theorem box17503_2_gram326_run : box17503_2_gram282_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_2_gram326_run0 :=
  box17503_2_gram326_run0_eq

def box17503_2_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram326_run0 0 0 8 10 (-143861397634744) false).map Grid.toRows)
def box17503_2_gram326_left : Option (Grid 11) := box17503_2_gram326_leftRows.map Grid.ofRows
theorem box17503_2_gram326_left_eq : splitChild? row17503Orientation.signs box17503_2_gram326_run0 0 0 8 10 (-143861397634744) false = box17503_2_gram326_left := by decide +kernel

def box17503_2_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram326_run0 0 0 8 10 (-143861397634744) true).map Grid.toRows)
def box17503_2_gram326_right : Option (Grid 11) := box17503_2_gram326_rightRows.map Grid.ofRows
theorem box17503_2_gram326_right_eq : splitChild? row17503Orientation.signs box17503_2_gram326_run0 0 0 8 10 (-143861397634744) true = box17503_2_gram326_right := by decide +kernel

theorem box17503_2_gram383_run : box17503_2_gram281_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram281_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram281_right

def box17503_2_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram281_right 0 0 1 10 (143861397634743) false).map Grid.toRows)
def box17503_2_gram383_left : Option (Grid 11) := box17503_2_gram383_leftRows.map Grid.ofRows
theorem box17503_2_gram383_left_eq : splitChild? row17503Orientation.signs box17503_2_gram281_right 0 0 1 10 (143861397634743) false = box17503_2_gram383_left := by decide +kernel

def box17503_2_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram281_right 0 0 1 10 (143861397634743) true).map Grid.toRows)
def box17503_2_gram383_right : Option (Grid 11) := box17503_2_gram383_rightRows.map Grid.ofRows
theorem box17503_2_gram383_right_eq : splitChild? row17503Orientation.signs box17503_2_gram281_right 0 0 1 10 (143861397634743) true = box17503_2_gram383_right := by decide +kernel

theorem box17503_2_gram384_run : box17503_2_gram383_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram383_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram383_left

def box17503_2_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram383_left 0 0 8 10 (-143861397634744) false).map Grid.toRows)
def box17503_2_gram384_left : Option (Grid 11) := box17503_2_gram384_leftRows.map Grid.ofRows
theorem box17503_2_gram384_left_eq : splitChild? row17503Orientation.signs box17503_2_gram383_left 0 0 8 10 (-143861397634744) false = box17503_2_gram384_left := by decide +kernel

def box17503_2_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram383_left 0 0 8 10 (-143861397634744) true).map Grid.toRows)
def box17503_2_gram384_right : Option (Grid 11) := box17503_2_gram384_rightRows.map Grid.ofRows
theorem box17503_2_gram384_right_eq : splitChild? row17503Orientation.signs box17503_2_gram383_left 0 0 8 10 (-143861397634744) true = box17503_2_gram384_right := by decide +kernel

def box17503_2_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram384_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a28582a5))).map Grid.toRows)
def box17503_2_gram385_run0 : Option (Grid 11) := box17503_2_gram385_run0Rows.map Grid.ofRows
theorem box17503_2_gram385_run0_eq : (box17503_2_gram384_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a28582a5)) = box17503_2_gram385_run0 := by decide +kernel

def box17503_2_gram385_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram385_run0.bind (run row17503Orientation.signs 2 0xa28582a5))).map Grid.toRows)
def box17503_2_gram385_run8 : Option (Grid 11) := box17503_2_gram385_run8Rows.map Grid.ofRows
theorem box17503_2_gram385_run8_eq : (box17503_2_gram385_run0.bind (run row17503Orientation.signs 2 0xa28582a5)) = box17503_2_gram385_run8 := by decide +kernel

theorem box17503_2_gram385_run : box17503_2_gram384_left.bind (run row17503Orientation.signs 10 0xa28582a5a28582a5a28582a5a28582a5a28582a5) = box17503_2_gram385_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a5a28582a5a28582a5a28582a5a28582a5 box17503_2_gram385_run0_eq (box17503_2_gram385_run8_eq)

def box17503_2_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram385_run8 0 0 1 8 (145555394350447) false).map Grid.toRows)
def box17503_2_gram385_left : Option (Grid 11) := box17503_2_gram385_leftRows.map Grid.ofRows
theorem box17503_2_gram385_left_eq : splitChild? row17503Orientation.signs box17503_2_gram385_run8 0 0 1 8 (145555394350447) false = box17503_2_gram385_left := by decide +kernel

def box17503_2_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram385_run8 0 0 1 8 (145555394350447) true).map Grid.toRows)
def box17503_2_gram385_right : Option (Grid 11) := box17503_2_gram385_rightRows.map Grid.ofRows
theorem box17503_2_gram385_right_eq : splitChild? row17503Orientation.signs box17503_2_gram385_run8 0 0 1 8 (145555394350447) true = box17503_2_gram385_right := by decide +kernel

theorem box17503_2_gram426_run : box17503_2_gram384_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram384_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram384_right

def box17503_2_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram384_right 0 0 1 8 (145555394350447) false).map Grid.toRows)
def box17503_2_gram426_left : Option (Grid 11) := box17503_2_gram426_leftRows.map Grid.ofRows
theorem box17503_2_gram426_left_eq : splitChild? row17503Orientation.signs box17503_2_gram384_right 0 0 1 8 (145555394350447) false = box17503_2_gram426_left := by decide +kernel

def box17503_2_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram384_right 0 0 1 8 (145555394350447) true).map Grid.toRows)
def box17503_2_gram426_right : Option (Grid 11) := box17503_2_gram426_rightRows.map Grid.ofRows
theorem box17503_2_gram426_right_eq : splitChild? row17503Orientation.signs box17503_2_gram384_right 0 0 1 8 (145555394350447) true = box17503_2_gram426_right := by decide +kernel

theorem box17503_2_gram427_run : box17503_2_gram426_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram426_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram426_left

def box17503_2_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram426_left 0 0 1 10 (118038431887946) false).map Grid.toRows)
def box17503_2_gram427_left : Option (Grid 11) := box17503_2_gram427_leftRows.map Grid.ofRows
theorem box17503_2_gram427_left_eq : splitChild? row17503Orientation.signs box17503_2_gram426_left 0 0 1 10 (118038431887946) false = box17503_2_gram427_left := by decide +kernel

def box17503_2_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram426_left 0 0 1 10 (118038431887946) true).map Grid.toRows)
def box17503_2_gram427_right : Option (Grid 11) := box17503_2_gram427_rightRows.map Grid.ofRows
theorem box17503_2_gram427_right_eq : splitChild? row17503Orientation.signs box17503_2_gram426_left 0 0 1 10 (118038431887946) true = box17503_2_gram427_right := by decide +kernel

def box17503_2_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram426_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_2_gram488_run0 : Option (Grid 11) := box17503_2_gram488_run0Rows.map Grid.ofRows
theorem box17503_2_gram488_run0_eq : (box17503_2_gram426_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_2_gram488_run0 := by decide +kernel

theorem box17503_2_gram488_run : box17503_2_gram426_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_2_gram488_run0 :=
  box17503_2_gram488_run0_eq

def box17503_2_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram488_run0 0 0 1 10 (118038431887946) false).map Grid.toRows)
def box17503_2_gram488_left : Option (Grid 11) := box17503_2_gram488_leftRows.map Grid.ofRows
theorem box17503_2_gram488_left_eq : splitChild? row17503Orientation.signs box17503_2_gram488_run0 0 0 1 10 (118038431887946) false = box17503_2_gram488_left := by decide +kernel

def box17503_2_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram488_run0 0 0 1 10 (118038431887946) true).map Grid.toRows)
def box17503_2_gram488_right : Option (Grid 11) := box17503_2_gram488_rightRows.map Grid.ofRows
theorem box17503_2_gram488_right_eq : splitChild? row17503Orientation.signs box17503_2_gram488_run0 0 0 1 10 (118038431887946) true = box17503_2_gram488_right := by decide +kernel

theorem box17503_2_gram489_run : box17503_2_gram488_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram488_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram488_left

def box17503_2_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram488_left 0 0 8 10 (-118038431887948) false).map Grid.toRows)
def box17503_2_gram489_left : Option (Grid 11) := box17503_2_gram489_leftRows.map Grid.ofRows
theorem box17503_2_gram489_left_eq : splitChild? row17503Orientation.signs box17503_2_gram488_left 0 0 8 10 (-118038431887948) false = box17503_2_gram489_left := by decide +kernel

def box17503_2_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram488_left 0 0 8 10 (-118038431887948) true).map Grid.toRows)
def box17503_2_gram489_right : Option (Grid 11) := box17503_2_gram489_rightRows.map Grid.ofRows
theorem box17503_2_gram489_right_eq : splitChild? row17503Orientation.signs box17503_2_gram488_left 0 0 8 10 (-118038431887948) true = box17503_2_gram489_right := by decide +kernel

def box17503_2_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram383_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_2_gram557_run0 : Option (Grid 11) := box17503_2_gram557_run0Rows.map Grid.ofRows
theorem box17503_2_gram557_run0_eq : (box17503_2_gram383_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_2_gram557_run0 := by decide +kernel

theorem box17503_2_gram557_run : box17503_2_gram383_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_2_gram557_run0 :=
  box17503_2_gram557_run0_eq

def box17503_2_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram557_run0 0 0 8 10 (-143861397634744) false).map Grid.toRows)
def box17503_2_gram557_left : Option (Grid 11) := box17503_2_gram557_leftRows.map Grid.ofRows
theorem box17503_2_gram557_left_eq : splitChild? row17503Orientation.signs box17503_2_gram557_run0 0 0 8 10 (-143861397634744) false = box17503_2_gram557_left := by decide +kernel

def box17503_2_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram557_run0 0 0 8 10 (-143861397634744) true).map Grid.toRows)
def box17503_2_gram557_right : Option (Grid 11) := box17503_2_gram557_rightRows.map Grid.ofRows
theorem box17503_2_gram557_right_eq : splitChild? row17503Orientation.signs box17503_2_gram557_run0 0 0 8 10 (-143861397634744) true = box17503_2_gram557_right := by decide +kernel

theorem box17503_2_gram567_run : box17503_2_gram557_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram557_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram557_right

def box17503_2_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram557_right 0 0 1 8 (145555394350447) false).map Grid.toRows)
def box17503_2_gram567_left : Option (Grid 11) := box17503_2_gram567_leftRows.map Grid.ofRows
theorem box17503_2_gram567_left_eq : splitChild? row17503Orientation.signs box17503_2_gram557_right 0 0 1 8 (145555394350447) false = box17503_2_gram567_left := by decide +kernel

def box17503_2_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram557_right 0 0 1 8 (145555394350447) true).map Grid.toRows)
def box17503_2_gram567_right : Option (Grid 11) := box17503_2_gram567_rightRows.map Grid.ofRows
theorem box17503_2_gram567_right_eq : splitChild? row17503Orientation.signs box17503_2_gram557_right 0 0 1 8 (145555394350447) true = box17503_2_gram567_right := by decide +kernel

theorem box17503_2_gram568_run : box17503_2_gram567_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram567_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram567_left

def box17503_2_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram567_left 0 0 1 10 (169684363381540) false).map Grid.toRows)
def box17503_2_gram568_left : Option (Grid 11) := box17503_2_gram568_leftRows.map Grid.ofRows
theorem box17503_2_gram568_left_eq : splitChild? row17503Orientation.signs box17503_2_gram567_left 0 0 1 10 (169684363381540) false = box17503_2_gram568_left := by decide +kernel

def box17503_2_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram567_left 0 0 1 10 (169684363381540) true).map Grid.toRows)
def box17503_2_gram568_right : Option (Grid 11) := box17503_2_gram568_rightRows.map Grid.ofRows
theorem box17503_2_gram568_right_eq : splitChild? row17503Orientation.signs box17503_2_gram567_left 0 0 1 10 (169684363381540) true = box17503_2_gram568_right := by decide +kernel

theorem box17503_2_gram624_run : box17503_2_gram280_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram280_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram280_right

def box17503_2_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram280_right 0 0 1 8 (95603459572557) false).map Grid.toRows)
def box17503_2_gram624_left : Option (Grid 11) := box17503_2_gram624_leftRows.map Grid.ofRows
theorem box17503_2_gram624_left_eq : splitChild? row17503Orientation.signs box17503_2_gram280_right 0 0 1 8 (95603459572557) false = box17503_2_gram624_left := by decide +kernel

def box17503_2_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram280_right 0 0 1 8 (95603459572557) true).map Grid.toRows)
def box17503_2_gram624_right : Option (Grid 11) := box17503_2_gram624_rightRows.map Grid.ofRows
theorem box17503_2_gram624_right_eq : splitChild? row17503Orientation.signs box17503_2_gram280_right 0 0 1 8 (95603459572557) true = box17503_2_gram624_right := by decide +kernel

theorem box17503_2_gram656_run : box17503_2_gram624_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram624_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram624_right

def box17503_2_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram624_right 0 0 1 10 (143861397634743) false).map Grid.toRows)
def box17503_2_gram656_left : Option (Grid 11) := box17503_2_gram656_leftRows.map Grid.ofRows
theorem box17503_2_gram656_left_eq : splitChild? row17503Orientation.signs box17503_2_gram624_right 0 0 1 10 (143861397634743) false = box17503_2_gram656_left := by decide +kernel

def box17503_2_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram624_right 0 0 1 10 (143861397634743) true).map Grid.toRows)
def box17503_2_gram656_right : Option (Grid 11) := box17503_2_gram656_rightRows.map Grid.ofRows
theorem box17503_2_gram656_right_eq : splitChild? row17503Orientation.signs box17503_2_gram624_right 0 0 1 10 (143861397634743) true = box17503_2_gram656_right := by decide +kernel

theorem box17503_2_gram657_run : box17503_2_gram656_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram656_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram656_left

def box17503_2_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram656_left 0 0 8 10 (-40569534647558) false).map Grid.toRows)
def box17503_2_gram657_left : Option (Grid 11) := box17503_2_gram657_leftRows.map Grid.ofRows
theorem box17503_2_gram657_left_eq : splitChild? row17503Orientation.signs box17503_2_gram656_left 0 0 8 10 (-40569534647558) false = box17503_2_gram657_left := by decide +kernel

def box17503_2_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram656_left 0 0 8 10 (-40569534647558) true).map Grid.toRows)
def box17503_2_gram657_right : Option (Grid 11) := box17503_2_gram657_rightRows.map Grid.ofRows
theorem box17503_2_gram657_right_eq : splitChild? row17503Orientation.signs box17503_2_gram656_left 0 0 8 10 (-40569534647558) true = box17503_2_gram657_right := by decide +kernel

theorem box17503_2_gram658_run : box17503_2_gram657_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram657_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram657_left

def box17503_2_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram657_left 0 0 1 8 (145555394350447) false).map Grid.toRows)
def box17503_2_gram658_left : Option (Grid 11) := box17503_2_gram658_leftRows.map Grid.ofRows
theorem box17503_2_gram658_left_eq : splitChild? row17503Orientation.signs box17503_2_gram657_left 0 0 1 8 (145555394350447) false = box17503_2_gram658_left := by decide +kernel

def box17503_2_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram657_left 0 0 1 8 (145555394350447) true).map Grid.toRows)
def box17503_2_gram658_right : Option (Grid 11) := box17503_2_gram658_rightRows.map Grid.ofRows
theorem box17503_2_gram658_right_eq : splitChild? row17503Orientation.signs box17503_2_gram657_left 0 0 1 8 (145555394350447) true = box17503_2_gram658_right := by decide +kernel

def box17503_2_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram658_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_2_gram688_run0 : Option (Grid 11) := box17503_2_gram688_run0Rows.map Grid.ofRows
theorem box17503_2_gram688_run0_eq : (box17503_2_gram658_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_2_gram688_run0 := by decide +kernel

theorem box17503_2_gram688_run : box17503_2_gram658_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_2_gram688_run0 :=
  box17503_2_gram688_run0_eq

def box17503_2_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram688_run0 0 0 1 10 (118038431887946) false).map Grid.toRows)
def box17503_2_gram688_left : Option (Grid 11) := box17503_2_gram688_leftRows.map Grid.ofRows
theorem box17503_2_gram688_left_eq : splitChild? row17503Orientation.signs box17503_2_gram688_run0 0 0 1 10 (118038431887946) false = box17503_2_gram688_left := by decide +kernel

def box17503_2_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram688_run0 0 0 1 10 (118038431887946) true).map Grid.toRows)
def box17503_2_gram688_right : Option (Grid 11) := box17503_2_gram688_rightRows.map Grid.ofRows
theorem box17503_2_gram688_right_eq : splitChild? row17503Orientation.signs box17503_2_gram688_run0 0 0 1 10 (118038431887946) true = box17503_2_gram688_right := by decide +kernel

def box17503_2_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram688_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_2_gram720_run0 : Option (Grid 11) := box17503_2_gram720_run0Rows.map Grid.ofRows
theorem box17503_2_gram720_run0_eq : (box17503_2_gram688_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_2_gram720_run0 := by decide +kernel

theorem box17503_2_gram720_run : box17503_2_gram688_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_2_gram720_run0 :=
  box17503_2_gram720_run0_eq

def box17503_2_gram720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram720_run0 0 0 8 10 (-66392500394355) false).map Grid.toRows)
def box17503_2_gram720_left : Option (Grid 11) := box17503_2_gram720_leftRows.map Grid.ofRows
theorem box17503_2_gram720_left_eq : splitChild? row17503Orientation.signs box17503_2_gram720_run0 0 0 8 10 (-66392500394355) false = box17503_2_gram720_left := by decide +kernel

def box17503_2_gram720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram720_run0 0 0 8 10 (-66392500394355) true).map Grid.toRows)
def box17503_2_gram720_right : Option (Grid 11) := box17503_2_gram720_rightRows.map Grid.ofRows
theorem box17503_2_gram720_right_eq : splitChild? row17503Orientation.signs box17503_2_gram720_run0 0 0 8 10 (-66392500394355) true = box17503_2_gram720_right := by decide +kernel

theorem box17503_2_gram771_run : box17503_2_gram657_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram657_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram657_right

def box17503_2_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram657_right 0 0 1 8 (145555394350447) false).map Grid.toRows)
def box17503_2_gram771_left : Option (Grid 11) := box17503_2_gram771_leftRows.map Grid.ofRows
theorem box17503_2_gram771_left_eq : splitChild? row17503Orientation.signs box17503_2_gram657_right 0 0 1 8 (145555394350447) false = box17503_2_gram771_left := by decide +kernel

def box17503_2_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram657_right 0 0 1 8 (145555394350447) true).map Grid.toRows)
def box17503_2_gram771_right : Option (Grid 11) := box17503_2_gram771_rightRows.map Grid.ofRows
theorem box17503_2_gram771_right_eq : splitChild? row17503Orientation.signs box17503_2_gram657_right 0 0 1 8 (145555394350447) true = box17503_2_gram771_right := by decide +kernel

def box17503_2_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram656_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_2_gram822_run0 : Option (Grid 11) := box17503_2_gram822_run0Rows.map Grid.ofRows
theorem box17503_2_gram822_run0_eq : (box17503_2_gram656_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_2_gram822_run0 := by decide +kernel

theorem box17503_2_gram822_run : box17503_2_gram656_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_2_gram822_run0 :=
  box17503_2_gram822_run0_eq

def box17503_2_gram822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram822_run0 0 0 8 10 (-40569534647558) false).map Grid.toRows)
def box17503_2_gram822_left : Option (Grid 11) := box17503_2_gram822_leftRows.map Grid.ofRows
theorem box17503_2_gram822_left_eq : splitChild? row17503Orientation.signs box17503_2_gram822_run0 0 0 8 10 (-40569534647558) false = box17503_2_gram822_left := by decide +kernel

def box17503_2_gram822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram822_run0 0 0 8 10 (-40569534647558) true).map Grid.toRows)
def box17503_2_gram822_right : Option (Grid 11) := box17503_2_gram822_rightRows.map Grid.ofRows
theorem box17503_2_gram822_right_eq : splitChild? row17503Orientation.signs box17503_2_gram822_run0 0 0 8 10 (-40569534647558) true = box17503_2_gram822_right := by decide +kernel

theorem box17503_2_gram823_run : box17503_2_gram822_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram822_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram822_left

def box17503_2_gram823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram822_left 0 0 1 8 (145555394350447) false).map Grid.toRows)
def box17503_2_gram823_left : Option (Grid 11) := box17503_2_gram823_leftRows.map Grid.ofRows
theorem box17503_2_gram823_left_eq : splitChild? row17503Orientation.signs box17503_2_gram822_left 0 0 1 8 (145555394350447) false = box17503_2_gram823_left := by decide +kernel

def box17503_2_gram823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram822_left 0 0 1 8 (145555394350447) true).map Grid.toRows)
def box17503_2_gram823_right : Option (Grid 11) := box17503_2_gram823_rightRows.map Grid.ofRows
theorem box17503_2_gram823_right_eq : splitChild? row17503Orientation.signs box17503_2_gram822_left 0 0 1 8 (145555394350447) true = box17503_2_gram823_right := by decide +kernel

theorem box17503_2_gram824_run : box17503_2_gram823_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram823_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram823_left

def box17503_2_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram823_left 0 0 1 10 (169684363381540) false).map Grid.toRows)
def box17503_2_gram824_left : Option (Grid 11) := box17503_2_gram824_leftRows.map Grid.ofRows
theorem box17503_2_gram824_left_eq : splitChild? row17503Orientation.signs box17503_2_gram823_left 0 0 1 10 (169684363381540) false = box17503_2_gram824_left := by decide +kernel

def box17503_2_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram823_left 0 0 1 10 (169684363381540) true).map Grid.toRows)
def box17503_2_gram824_right : Option (Grid 11) := box17503_2_gram824_rightRows.map Grid.ofRows
theorem box17503_2_gram824_right_eq : splitChild? row17503Orientation.signs box17503_2_gram823_left 0 0 1 10 (169684363381540) true = box17503_2_gram824_right := by decide +kernel

def box17503_2_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram823_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_2_gram901_run0 : Option (Grid 11) := box17503_2_gram901_run0Rows.map Grid.ofRows
theorem box17503_2_gram901_run0_eq : (box17503_2_gram823_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_2_gram901_run0 := by decide +kernel

theorem box17503_2_gram901_run : box17503_2_gram823_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_2_gram901_run0 :=
  box17503_2_gram901_run0_eq

def box17503_2_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram901_run0 0 0 1 10 (169684363381540) false).map Grid.toRows)
def box17503_2_gram901_left : Option (Grid 11) := box17503_2_gram901_leftRows.map Grid.ofRows
theorem box17503_2_gram901_left_eq : splitChild? row17503Orientation.signs box17503_2_gram901_run0 0 0 1 10 (169684363381540) false = box17503_2_gram901_left := by decide +kernel

def box17503_2_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram901_run0 0 0 1 10 (169684363381540) true).map Grid.toRows)
def box17503_2_gram901_right : Option (Grid 11) := box17503_2_gram901_rightRows.map Grid.ofRows
theorem box17503_2_gram901_right_eq : splitChild? row17503Orientation.signs box17503_2_gram901_run0 0 0 1 10 (169684363381540) true = box17503_2_gram901_right := by decide +kernel

theorem box17503_2_gram942_run : box17503_2_gram822_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram822_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram822_right

def box17503_2_gram942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram822_right 0 0 1 8 (145555394350447) false).map Grid.toRows)
def box17503_2_gram942_left : Option (Grid 11) := box17503_2_gram942_leftRows.map Grid.ofRows
theorem box17503_2_gram942_left_eq : splitChild? row17503Orientation.signs box17503_2_gram822_right 0 0 1 8 (145555394350447) false = box17503_2_gram942_left := by decide +kernel

def box17503_2_gram942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram822_right 0 0 1 8 (145555394350447) true).map Grid.toRows)
def box17503_2_gram942_right : Option (Grid 11) := box17503_2_gram942_rightRows.map Grid.ofRows
theorem box17503_2_gram942_right_eq : splitChild? row17503Orientation.signs box17503_2_gram822_right 0 0 1 8 (145555394350447) true = box17503_2_gram942_right := by decide +kernel

theorem box17503_2_gram978_run : box17503_2_gram942_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram942_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram942_right

def box17503_2_gram978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram942_right 0 0 1 10 (169684363381540) false).map Grid.toRows)
def box17503_2_gram978_left : Option (Grid 11) := box17503_2_gram978_leftRows.map Grid.ofRows
theorem box17503_2_gram978_left_eq : splitChild? row17503Orientation.signs box17503_2_gram942_right 0 0 1 10 (169684363381540) false = box17503_2_gram978_left := by decide +kernel

def box17503_2_gram978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram942_right 0 0 1 10 (169684363381540) true).map Grid.toRows)
def box17503_2_gram978_right : Option (Grid 11) := box17503_2_gram978_rightRows.map Grid.ofRows
theorem box17503_2_gram978_right_eq : splitChild? row17503Orientation.signs box17503_2_gram942_right 0 0 1 10 (169684363381540) true = box17503_2_gram978_right := by decide +kernel

def box17503_2_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram978_left.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
def box17503_2_gram979_run0 : Option (Grid 11) := box17503_2_gram979_run0Rows.map Grid.ofRows
theorem box17503_2_gram979_run0_eq : (box17503_2_gram978_left.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_2_gram979_run0 := by decide +kernel

theorem box17503_2_gram979_run : box17503_2_gram978_left.bind (run row17503Orientation.signs 1 0x91a4) = box17503_2_gram979_run0 :=
  box17503_2_gram979_run0_eq

def box17503_2_gram979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram979_run0 0 0 8 10 (-14746568900761) false).map Grid.toRows)
def box17503_2_gram979_left : Option (Grid 11) := box17503_2_gram979_leftRows.map Grid.ofRows
theorem box17503_2_gram979_left_eq : splitChild? row17503Orientation.signs box17503_2_gram979_run0 0 0 8 10 (-14746568900761) false = box17503_2_gram979_left := by decide +kernel

def box17503_2_gram979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram979_run0 0 0 8 10 (-14746568900761) true).map Grid.toRows)
def box17503_2_gram979_right : Option (Grid 11) := box17503_2_gram979_rightRows.map Grid.ofRows
theorem box17503_2_gram979_right_eq : splitChild? row17503Orientation.signs box17503_2_gram979_run0 0 0 8 10 (-14746568900761) true = box17503_2_gram979_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
