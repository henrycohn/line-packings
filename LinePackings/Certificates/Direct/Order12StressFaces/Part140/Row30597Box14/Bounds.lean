module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30597 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30597_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30597Pattern row30597Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box30597_14_start : Option (Grid 12) := box30597_14_startRows.map Grid.ofRows
theorem box30597_14_start_eq : (some (angleStart row30597Pattern row30597Cuts (208959985835573, 209329421742506))) = box30597_14_start := by decide +kernel

def box30597_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_start.bind (run row30597Orientation.signs 7 0xa6758475a1752175a7b2b7a2b062))).map Grid.toRows)
def box30597_14_gram0_run0 : Option (Grid 12) := box30597_14_gram0_run0Rows.map Grid.ofRows
theorem box30597_14_gram0_run0_eq : (box30597_14_start.bind (run row30597Orientation.signs 7 0xa6758475a1752175a7b2b7a2b062)) = box30597_14_gram0_run0 := by decide +kernel

theorem box30597_14_gram0_run : box30597_14_start.bind (run row30597Orientation.signs 7 0xa6758475a1752175a7b2b7a2b062) = box30597_14_gram0_run0 :=
  box30597_14_gram0_run0_eq

def box30597_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram0_run0 0 0 1 10 (146072739610484) false).map Grid.toRows)
def box30597_14_gram0_left : Option (Grid 12) := box30597_14_gram0_leftRows.map Grid.ofRows
theorem box30597_14_gram0_left_eq : splitChild? row30597Orientation.signs box30597_14_gram0_run0 0 0 1 10 (146072739610484) false = box30597_14_gram0_left := by decide +kernel

def box30597_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram0_run0 0 0 1 10 (146072739610484) true).map Grid.toRows)
def box30597_14_gram0_right : Option (Grid 12) := box30597_14_gram0_rightRows.map Grid.ofRows
theorem box30597_14_gram0_right_eq : splitChild? row30597Orientation.signs box30597_14_gram0_run0 0 0 1 10 (146072739610484) true = box30597_14_gram0_right := by decide +kernel

def box30597_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051))).map Grid.toRows)
def box30597_14_gram1_run0 : Option (Grid 12) := box30597_14_gram1_run0Rows.map Grid.ofRows
theorem box30597_14_gram1_run0_eq : (box30597_14_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051)) = box30597_14_gram1_run0 := by decide +kernel

theorem box30597_14_gram1_run : box30597_14_gram0_left.bind (run row30597Orientation.signs 4 0xb1a571a521a5a051) = box30597_14_gram1_run0 :=
  box30597_14_gram1_run0_eq

def box30597_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram1_run0 0 0 1 2 (114906997467964) false).map Grid.toRows)
def box30597_14_gram1_left : Option (Grid 12) := box30597_14_gram1_leftRows.map Grid.ofRows
theorem box30597_14_gram1_left_eq : splitChild? row30597Orientation.signs box30597_14_gram1_run0 0 0 1 2 (114906997467964) false = box30597_14_gram1_left := by decide +kernel

def box30597_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram1_run0 0 0 1 2 (114906997467964) true).map Grid.toRows)
def box30597_14_gram1_right : Option (Grid 12) := box30597_14_gram1_rightRows.map Grid.ofRows
theorem box30597_14_gram1_right_eq : splitChild? row30597Orientation.signs box30597_14_gram1_run0 0 0 1 2 (114906997467964) true = box30597_14_gram1_right := by decide +kernel

def box30597_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram1_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
def box30597_14_gram3_run0 : Option (Grid 12) := box30597_14_gram3_run0Rows.map Grid.ofRows
theorem box30597_14_gram3_run0_eq : (box30597_14_gram1_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_14_gram3_run0 := by decide +kernel

theorem box30597_14_gram3_run : box30597_14_gram1_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_14_gram3_run0 :=
  box30597_14_gram3_run0_eq

def box30597_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram3_run0 0 0 1 10 (114444398544473) false).map Grid.toRows)
def box30597_14_gram3_left : Option (Grid 12) := box30597_14_gram3_leftRows.map Grid.ofRows
theorem box30597_14_gram3_left_eq : splitChild? row30597Orientation.signs box30597_14_gram3_run0 0 0 1 10 (114444398544473) false = box30597_14_gram3_left := by decide +kernel

def box30597_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram3_run0 0 0 1 10 (114444398544473) true).map Grid.toRows)
def box30597_14_gram3_right : Option (Grid 12) := box30597_14_gram3_rightRows.map Grid.ofRows
theorem box30597_14_gram3_right_eq : splitChild? row30597Orientation.signs box30597_14_gram3_run0 0 0 1 10 (114444398544473) true = box30597_14_gram3_right := by decide +kernel

def box30597_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram0_right.bind (run row30597Orientation.signs 2 0x81a5a451))).map Grid.toRows)
def box30597_14_gram38_run0 : Option (Grid 12) := box30597_14_gram38_run0Rows.map Grid.ofRows
theorem box30597_14_gram38_run0_eq : (box30597_14_gram0_right.bind (run row30597Orientation.signs 2 0x81a5a451)) = box30597_14_gram38_run0 := by decide +kernel

theorem box30597_14_gram38_run : box30597_14_gram0_right.bind (run row30597Orientation.signs 2 0x81a5a451) = box30597_14_gram38_run0 :=
  box30597_14_gram38_run0_eq

def box30597_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram38_run0 0 0 1 2 (112216021543030) false).map Grid.toRows)
def box30597_14_gram38_left : Option (Grid 12) := box30597_14_gram38_leftRows.map Grid.ofRows
theorem box30597_14_gram38_left_eq : splitChild? row30597Orientation.signs box30597_14_gram38_run0 0 0 1 2 (112216021543030) false = box30597_14_gram38_left := by decide +kernel

def box30597_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram38_run0 0 0 1 2 (112216021543030) true).map Grid.toRows)
def box30597_14_gram38_right : Option (Grid 12) := box30597_14_gram38_rightRows.map Grid.ofRows
theorem box30597_14_gram38_right_eq : splitChild? row30597Orientation.signs box30597_14_gram38_run0 0 0 1 2 (112216021543030) true = box30597_14_gram38_right := by decide +kernel

def box30597_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram38_left.bind (run row30597Orientation.signs 11 0x71547152547121607154605254717154715250212160))).map Grid.toRows)
def box30597_14_gram39_run0 : Option (Grid 12) := box30597_14_gram39_run0Rows.map Grid.ofRows
theorem box30597_14_gram39_run0_eq : (box30597_14_gram38_left.bind (run row30597Orientation.signs 11 0x71547152547121607154605254717154715250212160)) = box30597_14_gram39_run0 := by decide +kernel

theorem box30597_14_gram39_run : box30597_14_gram38_left.bind (run row30597Orientation.signs 11 0x71547152547121607154605254717154715250212160) = box30597_14_gram39_run0 :=
  box30597_14_gram39_run0_eq

def box30597_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram39_run0 0 0 1 10 (177701080676495) false).map Grid.toRows)
def box30597_14_gram39_left : Option (Grid 12) := box30597_14_gram39_leftRows.map Grid.ofRows
theorem box30597_14_gram39_left_eq : splitChild? row30597Orientation.signs box30597_14_gram39_run0 0 0 1 10 (177701080676495) false = box30597_14_gram39_left := by decide +kernel

def box30597_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram39_run0 0 0 1 10 (177701080676495) true).map Grid.toRows)
def box30597_14_gram39_right : Option (Grid 12) := box30597_14_gram39_rightRows.map Grid.ofRows
theorem box30597_14_gram39_right_eq : splitChild? row30597Orientation.signs box30597_14_gram39_run0 0 0 1 10 (177701080676495) true = box30597_14_gram39_right := by decide +kernel

def box30597_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram38_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
def box30597_14_gram48_run0 : Option (Grid 12) := box30597_14_gram48_run0Rows.map Grid.ofRows
theorem box30597_14_gram48_run0_eq : (box30597_14_gram38_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_14_gram48_run0 := by decide +kernel

theorem box30597_14_gram48_run : box30597_14_gram38_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_14_gram48_run0 :=
  box30597_14_gram48_run0_eq

def box30597_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram48_run0 0 0 1 10 (177701080676495) false).map Grid.toRows)
def box30597_14_gram48_left : Option (Grid 12) := box30597_14_gram48_leftRows.map Grid.ofRows
theorem box30597_14_gram48_left_eq : splitChild? row30597Orientation.signs box30597_14_gram48_run0 0 0 1 10 (177701080676495) false = box30597_14_gram48_left := by decide +kernel

def box30597_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram48_run0 0 0 1 10 (177701080676495) true).map Grid.toRows)
def box30597_14_gram48_right : Option (Grid 12) := box30597_14_gram48_rightRows.map Grid.ofRows
theorem box30597_14_gram48_right_eq : splitChild? row30597Orientation.signs box30597_14_gram48_run0 0 0 1 10 (177701080676495) true = box30597_14_gram48_right := by decide +kernel

theorem box30597_14_gram74_run : box30597_14_gram48_right.bind (run row30597Orientation.signs 0 0x0) = box30597_14_gram48_right :=
  run_from_zero row30597Orientation.signs 0 box30597_14_gram48_right

def box30597_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram48_right 0 0 1 2 (139786699120541) false).map Grid.toRows)
def box30597_14_gram74_left : Option (Grid 12) := box30597_14_gram74_leftRows.map Grid.ofRows
theorem box30597_14_gram74_left_eq : splitChild? row30597Orientation.signs box30597_14_gram48_right 0 0 1 2 (139786699120541) false = box30597_14_gram74_left := by decide +kernel

def box30597_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram48_right 0 0 1 2 (139786699120541) true).map Grid.toRows)
def box30597_14_gram74_right : Option (Grid 12) := box30597_14_gram74_rightRows.map Grid.ofRows
theorem box30597_14_gram74_right_eq : splitChild? row30597Orientation.signs box30597_14_gram48_right 0 0 1 2 (139786699120541) true = box30597_14_gram74_right := by decide +kernel

def box30597_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram74_left.bind (run row30597Orientation.signs 3 0x645254717152))).map Grid.toRows)
def box30597_14_gram75_run0 : Option (Grid 12) := box30597_14_gram75_run0Rows.map Grid.ofRows
theorem box30597_14_gram75_run0_eq : (box30597_14_gram74_left.bind (run row30597Orientation.signs 3 0x645254717152)) = box30597_14_gram75_run0 := by decide +kernel

theorem box30597_14_gram75_run : box30597_14_gram74_left.bind (run row30597Orientation.signs 3 0x645254717152) = box30597_14_gram75_run0 :=
  box30597_14_gram75_run0_eq

def box30597_14_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram75_run0 0 0 1 10 (193515251209500) false).map Grid.toRows)
def box30597_14_gram75_left : Option (Grid 12) := box30597_14_gram75_leftRows.map Grid.ofRows
theorem box30597_14_gram75_left_eq : splitChild? row30597Orientation.signs box30597_14_gram75_run0 0 0 1 10 (193515251209500) false = box30597_14_gram75_left := by decide +kernel

def box30597_14_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram75_run0 0 0 1 10 (193515251209500) true).map Grid.toRows)
def box30597_14_gram75_right : Option (Grid 12) := box30597_14_gram75_rightRows.map Grid.ofRows
theorem box30597_14_gram75_right_eq : splitChild? row30597Orientation.signs box30597_14_gram75_run0 0 0 1 10 (193515251209500) true = box30597_14_gram75_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
