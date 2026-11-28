module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22007 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22007_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22007Pattern row22007Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box22007_14_start : Option (Grid 12) := box22007_14_startRows.map Grid.ofRows
theorem box22007_14_start_eq : (some (angleStart row22007Pattern row22007Cuts (208959985835573, 209329421742506))) = box22007_14_start := by decide +kernel

def box22007_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_start.bind (run row22007Orientation.signs 9 0x215332102153438132518531946021303210))).map Grid.toRows)
def box22007_14_gram0_run0 : Option (Grid 12) := box22007_14_gram0_run0Rows.map Grid.ofRows
theorem box22007_14_gram0_run0_eq : (box22007_14_start.bind (run row22007Orientation.signs 9 0x215332102153438132518531946021303210)) = box22007_14_gram0_run0 := by decide +kernel

theorem box22007_14_gram0_run : box22007_14_start.bind (run row22007Orientation.signs 9 0x215332102153438132518531946021303210) = box22007_14_gram0_run0 :=
  box22007_14_gram0_run0_eq

def box22007_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram0_run0 0 0 0 7 (129741838914344) false).map Grid.toRows)
def box22007_14_gram0_left : Option (Grid 12) := box22007_14_gram0_leftRows.map Grid.ofRows
theorem box22007_14_gram0_left_eq : splitChild? row22007Orientation.signs box22007_14_gram0_run0 0 0 0 7 (129741838914344) false = box22007_14_gram0_left := by decide +kernel

def box22007_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram0_run0 0 0 0 7 (129741838914344) true).map Grid.toRows)
def box22007_14_gram0_right : Option (Grid 12) := box22007_14_gram0_rightRows.map Grid.ofRows
theorem box22007_14_gram0_right_eq : splitChild? row22007Orientation.signs box22007_14_gram0_run0 0 0 0 7 (129741838914344) true = box22007_14_gram0_right := by decide +kernel

def box22007_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram0_right.bind (run row22007Orientation.signs 2 0x21303210))).map Grid.toRows)
def box22007_14_gram2_run0 : Option (Grid 12) := box22007_14_gram2_run0Rows.map Grid.ofRows
theorem box22007_14_gram2_run0_eq : (box22007_14_gram0_right.bind (run row22007Orientation.signs 2 0x21303210)) = box22007_14_gram2_run0 := by decide +kernel

theorem box22007_14_gram2_run : box22007_14_gram0_right.bind (run row22007Orientation.signs 2 0x21303210) = box22007_14_gram2_run0 :=
  box22007_14_gram2_run0_eq

def box22007_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram2_run0 0 0 0 7 (169535630328425) false).map Grid.toRows)
def box22007_14_gram2_left : Option (Grid 12) := box22007_14_gram2_leftRows.map Grid.ofRows
theorem box22007_14_gram2_left_eq : splitChild? row22007Orientation.signs box22007_14_gram2_run0 0 0 0 7 (169535630328425) false = box22007_14_gram2_left := by decide +kernel

def box22007_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram2_run0 0 0 0 7 (169535630328425) true).map Grid.toRows)
def box22007_14_gram2_right : Option (Grid 12) := box22007_14_gram2_rightRows.map Grid.ofRows
theorem box22007_14_gram2_right_eq : splitChild? row22007Orientation.signs box22007_14_gram2_run0 0 0 0 7 (169535630328425) true = box22007_14_gram2_right := by decide +kernel

def box22007_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram2_left.bind (run row22007Orientation.signs 2 0x60727420))).map Grid.toRows)
def box22007_14_gram3_run0 : Option (Grid 12) := box22007_14_gram3_run0Rows.map Grid.ofRows
theorem box22007_14_gram3_run0_eq : (box22007_14_gram2_left.bind (run row22007Orientation.signs 2 0x60727420)) = box22007_14_gram3_run0 := by decide +kernel

theorem box22007_14_gram3_run : box22007_14_gram2_left.bind (run row22007Orientation.signs 2 0x60727420) = box22007_14_gram3_run0 :=
  box22007_14_gram3_run0_eq

def box22007_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram3_run0 0 0 1 2 (87413832839167) false).map Grid.toRows)
def box22007_14_gram3_left : Option (Grid 12) := box22007_14_gram3_leftRows.map Grid.ofRows
theorem box22007_14_gram3_left_eq : splitChild? row22007Orientation.signs box22007_14_gram3_run0 0 0 1 2 (87413832839167) false = box22007_14_gram3_left := by decide +kernel

def box22007_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram3_run0 0 0 1 2 (87413832839167) true).map Grid.toRows)
def box22007_14_gram3_right : Option (Grid 12) := box22007_14_gram3_rightRows.map Grid.ofRows
theorem box22007_14_gram3_right_eq : splitChild? row22007Orientation.signs box22007_14_gram3_run0 0 0 1 2 (87413832839167) true = box22007_14_gram3_right := by decide +kernel

theorem box22007_14_gram28_run : box22007_14_gram2_right.bind (run row22007Orientation.signs 0 0x0) = box22007_14_gram2_right :=
  run_from_zero row22007Orientation.signs 0 box22007_14_gram2_right

def box22007_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram2_right 0 0 1 2 (87413832839167) false).map Grid.toRows)
def box22007_14_gram28_left : Option (Grid 12) := box22007_14_gram28_leftRows.map Grid.ofRows
theorem box22007_14_gram28_left_eq : splitChild? row22007Orientation.signs box22007_14_gram2_right 0 0 1 2 (87413832839167) false = box22007_14_gram28_left := by decide +kernel

def box22007_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram2_right 0 0 1 2 (87413832839167) true).map Grid.toRows)
def box22007_14_gram28_right : Option (Grid 12) := box22007_14_gram28_rightRows.map Grid.ofRows
theorem box22007_14_gram28_right_eq : splitChild? row22007Orientation.signs box22007_14_gram2_right 0 0 1 2 (87413832839167) true = box22007_14_gram28_right := by decide +kernel

def box22007_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram28_left.bind (run row22007Orientation.signs 5 0x65425432325143213210))).map Grid.toRows)
def box22007_14_gram29_run0 : Option (Grid 12) := box22007_14_gram29_run0Rows.map Grid.ofRows
theorem box22007_14_gram29_run0_eq : (box22007_14_gram28_left.bind (run row22007Orientation.signs 5 0x65425432325143213210)) = box22007_14_gram29_run0 := by decide +kernel

theorem box22007_14_gram29_run : box22007_14_gram28_left.bind (run row22007Orientation.signs 5 0x65425432325143213210) = box22007_14_gram29_run0 :=
  box22007_14_gram29_run0_eq

def box22007_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram29_run0 0 0 0 7 (189432526035465) false).map Grid.toRows)
def box22007_14_gram29_left : Option (Grid 12) := box22007_14_gram29_leftRows.map Grid.ofRows
theorem box22007_14_gram29_left_eq : splitChild? row22007Orientation.signs box22007_14_gram29_run0 0 0 0 7 (189432526035465) false = box22007_14_gram29_left := by decide +kernel

def box22007_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram29_run0 0 0 0 7 (189432526035465) true).map Grid.toRows)
def box22007_14_gram29_right : Option (Grid 12) := box22007_14_gram29_rightRows.map Grid.ofRows
theorem box22007_14_gram29_right_eq : splitChild? row22007Orientation.signs box22007_14_gram29_run0 0 0 0 7 (189432526035465) true = box22007_14_gram29_right := by decide +kernel

def box22007_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram29_right.bind (run row22007Orientation.signs 3 0x863282717120))).map Grid.toRows)
def box22007_14_gram45_run0 : Option (Grid 12) := box22007_14_gram45_run0Rows.map Grid.ofRows
theorem box22007_14_gram45_run0_eq : (box22007_14_gram29_right.bind (run row22007Orientation.signs 3 0x863282717120)) = box22007_14_gram45_run0 := by decide +kernel

theorem box22007_14_gram45_run : box22007_14_gram29_right.bind (run row22007Orientation.signs 3 0x863282717120) = box22007_14_gram45_run0 :=
  box22007_14_gram45_run0_eq

def box22007_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram45_run0 0 0 1 2 (72483387270385) false).map Grid.toRows)
def box22007_14_gram45_left : Option (Grid 12) := box22007_14_gram45_leftRows.map Grid.ofRows
theorem box22007_14_gram45_left_eq : splitChild? row22007Orientation.signs box22007_14_gram45_run0 0 0 1 2 (72483387270385) false = box22007_14_gram45_left := by decide +kernel

def box22007_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram45_run0 0 0 1 2 (72483387270385) true).map Grid.toRows)
def box22007_14_gram45_right : Option (Grid 12) := box22007_14_gram45_rightRows.map Grid.ofRows
theorem box22007_14_gram45_right_eq : splitChild? row22007Orientation.signs box22007_14_gram45_run0 0 0 1 2 (72483387270385) true = box22007_14_gram45_right := by decide +kernel

def box22007_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram45_right.bind (run row22007Orientation.signs 7 0x7532745154215321502173203210))).map Grid.toRows)
def box22007_14_gram47_run0 : Option (Grid 12) := box22007_14_gram47_run0Rows.map Grid.ofRows
theorem box22007_14_gram47_run0_eq : (box22007_14_gram45_right.bind (run row22007Orientation.signs 7 0x7532745154215321502173203210)) = box22007_14_gram47_run0 := by decide +kernel

theorem box22007_14_gram47_run : box22007_14_gram45_right.bind (run row22007Orientation.signs 7 0x7532745154215321502173203210) = box22007_14_gram47_run0 :=
  box22007_14_gram47_run0_eq

def box22007_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram47_run0 0 0 0 7 (199380973888985) false).map Grid.toRows)
def box22007_14_gram47_left : Option (Grid 12) := box22007_14_gram47_leftRows.map Grid.ofRows
theorem box22007_14_gram47_left_eq : splitChild? row22007Orientation.signs box22007_14_gram47_run0 0 0 0 7 (199380973888985) false = box22007_14_gram47_left := by decide +kernel

def box22007_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram47_run0 0 0 0 7 (199380973888985) true).map Grid.toRows)
def box22007_14_gram47_right : Option (Grid 12) := box22007_14_gram47_rightRows.map Grid.ofRows
theorem box22007_14_gram47_right_eq : splitChild? row22007Orientation.signs box22007_14_gram47_run0 0 0 0 7 (199380973888985) true = box22007_14_gram47_right := by decide +kernel

def box22007_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram47_right.bind (run row22007Orientation.signs 5 0xb265b690b06565206072))).map Grid.toRows)
def box22007_14_gram55_run0 : Option (Grid 12) := box22007_14_gram55_run0Rows.map Grid.ofRows
theorem box22007_14_gram55_run0_eq : (box22007_14_gram47_right.bind (run row22007Orientation.signs 5 0xb265b690b06565206072)) = box22007_14_gram55_run0 := by decide +kernel

theorem box22007_14_gram55_run : box22007_14_gram47_right.bind (run row22007Orientation.signs 5 0xb265b690b06565206072) = box22007_14_gram55_run0 :=
  box22007_14_gram55_run0_eq

def box22007_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram55_run0 0 0 1 2 (79948610054776) false).map Grid.toRows)
def box22007_14_gram55_left : Option (Grid 12) := box22007_14_gram55_leftRows.map Grid.ofRows
theorem box22007_14_gram55_left_eq : splitChild? row22007Orientation.signs box22007_14_gram55_run0 0 0 1 2 (79948610054776) false = box22007_14_gram55_left := by decide +kernel

def box22007_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram55_run0 0 0 1 2 (79948610054776) true).map Grid.toRows)
def box22007_14_gram55_right : Option (Grid 12) := box22007_14_gram55_rightRows.map Grid.ofRows
theorem box22007_14_gram55_right_eq : splitChild? row22007Orientation.signs box22007_14_gram55_run0 0 0 1 2 (79948610054776) true = box22007_14_gram55_right := by decide +kernel

def box22007_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram28_right.bind (run row22007Orientation.signs 5 0x65425432432121303210))).map Grid.toRows)
def box22007_14_gram66_run0 : Option (Grid 12) := box22007_14_gram66_run0Rows.map Grid.ofRows
theorem box22007_14_gram66_run0_eq : (box22007_14_gram28_right.bind (run row22007Orientation.signs 5 0x65425432432121303210)) = box22007_14_gram66_run0 := by decide +kernel

theorem box22007_14_gram66_run : box22007_14_gram28_right.bind (run row22007Orientation.signs 5 0x65425432432121303210) = box22007_14_gram66_run0 :=
  box22007_14_gram66_run0_eq

def box22007_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram66_run0 0 0 0 7 (189432526035465) false).map Grid.toRows)
def box22007_14_gram66_left : Option (Grid 12) := box22007_14_gram66_leftRows.map Grid.ofRows
theorem box22007_14_gram66_left_eq : splitChild? row22007Orientation.signs box22007_14_gram66_run0 0 0 0 7 (189432526035465) false = box22007_14_gram66_left := by decide +kernel

def box22007_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram66_run0 0 0 0 7 (189432526035465) true).map Grid.toRows)
def box22007_14_gram66_right : Option (Grid 12) := box22007_14_gram66_rightRows.map Grid.ofRows
theorem box22007_14_gram66_right_eq : splitChild? row22007Orientation.signs box22007_14_gram66_run0 0 0 0 7 (189432526035465) true = box22007_14_gram66_right := by decide +kernel

def box22007_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram66_left.bind (run row22007Orientation.signs 5 0x86726072827174207120))).map Grid.toRows)
def box22007_14_gram67_run0 : Option (Grid 12) := box22007_14_gram67_run0Rows.map Grid.ofRows
theorem box22007_14_gram67_run0_eq : (box22007_14_gram66_left.bind (run row22007Orientation.signs 5 0x86726072827174207120)) = box22007_14_gram67_run0 := by decide +kernel

theorem box22007_14_gram67_run : box22007_14_gram66_left.bind (run row22007Orientation.signs 5 0x86726072827174207120) = box22007_14_gram67_run0 :=
  box22007_14_gram67_run0_eq

def box22007_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram67_run0 0 0 1 2 (97394315982115) false).map Grid.toRows)
def box22007_14_gram67_left : Option (Grid 12) := box22007_14_gram67_leftRows.map Grid.ofRows
theorem box22007_14_gram67_left_eq : splitChild? row22007Orientation.signs box22007_14_gram67_run0 0 0 1 2 (97394315982115) false = box22007_14_gram67_left := by decide +kernel

def box22007_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram67_run0 0 0 1 2 (97394315982115) true).map Grid.toRows)
def box22007_14_gram67_right : Option (Grid 12) := box22007_14_gram67_rightRows.map Grid.ofRows
theorem box22007_14_gram67_right_eq : splitChild? row22007Orientation.signs box22007_14_gram67_run0 0 0 1 2 (97394315982115) true = box22007_14_gram67_right := by decide +kernel

def box22007_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_14_gram66_right.bind (run row22007Orientation.signs 4 0x8632827173207120))).map Grid.toRows)
def box22007_14_gram82_run0 : Option (Grid 12) := box22007_14_gram82_run0Rows.map Grid.ofRows
theorem box22007_14_gram82_run0_eq : (box22007_14_gram66_right.bind (run row22007Orientation.signs 4 0x8632827173207120)) = box22007_14_gram82_run0 := by decide +kernel

theorem box22007_14_gram82_run : box22007_14_gram66_right.bind (run row22007Orientation.signs 4 0x8632827173207120) = box22007_14_gram82_run0 :=
  box22007_14_gram82_run0_eq

def box22007_14_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram82_run0 0 0 1 2 (97394315982115) false).map Grid.toRows)
def box22007_14_gram82_left : Option (Grid 12) := box22007_14_gram82_leftRows.map Grid.ofRows
theorem box22007_14_gram82_left_eq : splitChild? row22007Orientation.signs box22007_14_gram82_run0 0 0 1 2 (97394315982115) false = box22007_14_gram82_left := by decide +kernel

def box22007_14_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_14_gram82_run0 0 0 1 2 (97394315982115) true).map Grid.toRows)
def box22007_14_gram82_right : Option (Grid 12) := box22007_14_gram82_rightRows.map Grid.ofRows
theorem box22007_14_gram82_right_eq : splitChild? row22007Orientation.signs box22007_14_gram82_run0 0 0 1 2 (97394315982115) true = box22007_14_gram82_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
