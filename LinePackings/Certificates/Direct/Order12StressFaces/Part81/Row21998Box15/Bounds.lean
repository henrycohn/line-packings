module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21998 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21998_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21998Pattern row21998Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box21998_15_start : Option (Grid 12) := box21998_15_startRows.map Grid.ofRows
theorem box21998_15_start_eq : (some (angleStart row21998Pattern row21998Cuts (209329421742506, 209698857649439))) = box21998_15_start := by decide +kernel

def box21998_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_start.bind (run row21998Orientation.signs 21 0x215321303210215321303210215321303210215321303210215321303210215321303210853121303210))).map Grid.toRows)
def box21998_15_gram0_run0 : Option (Grid 12) := box21998_15_gram0_run0Rows.map Grid.ofRows
theorem box21998_15_gram0_run0_eq : (box21998_15_start.bind (run row21998Orientation.signs 21 0x215321303210215321303210215321303210215321303210215321303210215321303210853121303210)) = box21998_15_gram0_run0 := by decide +kernel

theorem box21998_15_gram0_run : box21998_15_start.bind (run row21998Orientation.signs 21 0x215321303210215321303210215321303210215321303210215321303210215321303210853121303210) = box21998_15_gram0_run0 :=
  box21998_15_gram0_run0_eq

def box21998_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram0_run0 0 0 0 8 (121726370613165) false).map Grid.toRows)
def box21998_15_gram0_left : Option (Grid 12) := box21998_15_gram0_leftRows.map Grid.ofRows
theorem box21998_15_gram0_left_eq : splitChild? row21998Orientation.signs box21998_15_gram0_run0 0 0 0 8 (121726370613165) false = box21998_15_gram0_left := by decide +kernel

def box21998_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram0_run0 0 0 0 8 (121726370613165) true).map Grid.toRows)
def box21998_15_gram0_right : Option (Grid 12) := box21998_15_gram0_rightRows.map Grid.ofRows
theorem box21998_15_gram0_right_eq : splitChild? row21998Orientation.signs box21998_15_gram0_run0 0 0 0 8 (121726370613165) true = box21998_15_gram0_right := by decide +kernel

def box21998_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram0_right.bind (run row21998Orientation.signs 1 0x5021))).map Grid.toRows)
def box21998_15_gram2_run0 : Option (Grid 12) := box21998_15_gram2_run0Rows.map Grid.ofRows
theorem box21998_15_gram2_run0_eq : (box21998_15_gram0_right.bind (run row21998Orientation.signs 1 0x5021)) = box21998_15_gram2_run0 := by decide +kernel

theorem box21998_15_gram2_run : box21998_15_gram0_right.bind (run row21998Orientation.signs 1 0x5021) = box21998_15_gram2_run0 :=
  box21998_15_gram2_run0_eq

def box21998_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram2_run0 0 0 2 8 (116130070528409) false).map Grid.toRows)
def box21998_15_gram2_left : Option (Grid 12) := box21998_15_gram2_leftRows.map Grid.ofRows
theorem box21998_15_gram2_left_eq : splitChild? row21998Orientation.signs box21998_15_gram2_run0 0 0 2 8 (116130070528409) false = box21998_15_gram2_left := by decide +kernel

def box21998_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram2_run0 0 0 2 8 (116130070528409) true).map Grid.toRows)
def box21998_15_gram2_right : Option (Grid 12) := box21998_15_gram2_rightRows.map Grid.ofRows
theorem box21998_15_gram2_right_eq : splitChild? row21998Orientation.signs box21998_15_gram2_run0 0 0 2 8 (116130070528409) true = box21998_15_gram2_right := by decide +kernel

theorem box21998_15_gram3_run : box21998_15_gram2_left.bind (run row21998Orientation.signs 0 0x0) = box21998_15_gram2_left :=
  run_from_zero row21998Orientation.signs 0 box21998_15_gram2_left

def box21998_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram2_left 0 0 0 8 (165712614131302) false).map Grid.toRows)
def box21998_15_gram3_left : Option (Grid 12) := box21998_15_gram3_leftRows.map Grid.ofRows
theorem box21998_15_gram3_left_eq : splitChild? row21998Orientation.signs box21998_15_gram2_left 0 0 0 8 (165712614131302) false = box21998_15_gram3_left := by decide +kernel

def box21998_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram2_left 0 0 0 8 (165712614131302) true).map Grid.toRows)
def box21998_15_gram3_right : Option (Grid 12) := box21998_15_gram3_rightRows.map Grid.ofRows
theorem box21998_15_gram3_right_eq : splitChild? row21998Orientation.signs box21998_15_gram2_left 0 0 0 8 (165712614131302) true = box21998_15_gram3_right := by decide +kernel

def box21998_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram3_left.bind (run row21998Orientation.signs 1 0x9083))).map Grid.toRows)
def box21998_15_gram4_run0 : Option (Grid 12) := box21998_15_gram4_run0Rows.map Grid.ofRows
theorem box21998_15_gram4_run0_eq : (box21998_15_gram3_left.bind (run row21998Orientation.signs 1 0x9083)) = box21998_15_gram4_run0 := by decide +kernel

theorem box21998_15_gram4_run : box21998_15_gram3_left.bind (run row21998Orientation.signs 1 0x9083) = box21998_15_gram4_run0 :=
  box21998_15_gram4_run0_eq

def box21998_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram4_run0 0 0 2 8 (73003221241005) false).map Grid.toRows)
def box21998_15_gram4_left : Option (Grid 12) := box21998_15_gram4_leftRows.map Grid.ofRows
theorem box21998_15_gram4_left_eq : splitChild? row21998Orientation.signs box21998_15_gram4_run0 0 0 2 8 (73003221241005) false = box21998_15_gram4_left := by decide +kernel

def box21998_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram4_run0 0 0 2 8 (73003221241005) true).map Grid.toRows)
def box21998_15_gram4_right : Option (Grid 12) := box21998_15_gram4_rightRows.map Grid.ofRows
theorem box21998_15_gram4_right_eq : splitChild? row21998Orientation.signs box21998_15_gram4_run0 0 0 2 8 (73003221241005) true = box21998_15_gram4_right := by decide +kernel

def box21998_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram3_right.bind (run row21998Orientation.signs 2 0x71208230))).map Grid.toRows)
def box21998_15_gram23_run0 : Option (Grid 12) := box21998_15_gram23_run0Rows.map Grid.ofRows
theorem box21998_15_gram23_run0_eq : (box21998_15_gram3_right.bind (run row21998Orientation.signs 2 0x71208230)) = box21998_15_gram23_run0 := by decide +kernel

theorem box21998_15_gram23_run : box21998_15_gram3_right.bind (run row21998Orientation.signs 2 0x71208230) = box21998_15_gram23_run0 :=
  box21998_15_gram23_run0_eq

def box21998_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram23_run0 0 0 2 8 (76074354964251) false).map Grid.toRows)
def box21998_15_gram23_left : Option (Grid 12) := box21998_15_gram23_leftRows.map Grid.ofRows
theorem box21998_15_gram23_left_eq : splitChild? row21998Orientation.signs box21998_15_gram23_run0 0 0 2 8 (76074354964251) false = box21998_15_gram23_left := by decide +kernel

def box21998_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram23_run0 0 0 2 8 (76074354964251) true).map Grid.toRows)
def box21998_15_gram23_right : Option (Grid 12) := box21998_15_gram23_rightRows.map Grid.ofRows
theorem box21998_15_gram23_right_eq : splitChild? row21998Orientation.signs box21998_15_gram23_run0 0 0 2 8 (76074354964251) true = box21998_15_gram23_right := by decide +kernel

theorem box21998_15_gram24_run : box21998_15_gram23_left.bind (run row21998Orientation.signs 0 0x0) = box21998_15_gram23_left :=
  run_from_zero row21998Orientation.signs 0 box21998_15_gram23_left

def box21998_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram23_left 0 0 0 8 (186059043502563) false).map Grid.toRows)
def box21998_15_gram24_left : Option (Grid 12) := box21998_15_gram24_leftRows.map Grid.ofRows
theorem box21998_15_gram24_left_eq : splitChild? row21998Orientation.signs box21998_15_gram23_left 0 0 0 8 (186059043502563) false = box21998_15_gram24_left := by decide +kernel

def box21998_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram23_left 0 0 0 8 (186059043502563) true).map Grid.toRows)
def box21998_15_gram24_right : Option (Grid 12) := box21998_15_gram24_rightRows.map Grid.ofRows
theorem box21998_15_gram24_right_eq : splitChild? row21998Orientation.signs box21998_15_gram23_left 0 0 0 8 (186059043502563) true = box21998_15_gram24_right := by decide +kernel

def box21998_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram24_left.bind (run row21998Orientation.signs 7 0xb093978391839083738291808130))).map Grid.toRows)
def box21998_15_gram25_run0 : Option (Grid 12) := box21998_15_gram25_run0Rows.map Grid.ofRows
theorem box21998_15_gram25_run0_eq : (box21998_15_gram24_left.bind (run row21998Orientation.signs 7 0xb093978391839083738291808130)) = box21998_15_gram25_run0 := by decide +kernel

theorem box21998_15_gram25_run : box21998_15_gram24_left.bind (run row21998Orientation.signs 7 0xb093978391839083738291808130) = box21998_15_gram25_run0 :=
  box21998_15_gram25_run0_eq

def box21998_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram25_run0 0 0 2 8 (56046497182172) false).map Grid.toRows)
def box21998_15_gram25_left : Option (Grid 12) := box21998_15_gram25_leftRows.map Grid.ofRows
theorem box21998_15_gram25_left_eq : splitChild? row21998Orientation.signs box21998_15_gram25_run0 0 0 2 8 (56046497182172) false = box21998_15_gram25_left := by decide +kernel

def box21998_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram25_run0 0 0 2 8 (56046497182172) true).map Grid.toRows)
def box21998_15_gram25_right : Option (Grid 12) := box21998_15_gram25_rightRows.map Grid.ofRows
theorem box21998_15_gram25_right_eq : splitChild? row21998Orientation.signs box21998_15_gram25_run0 0 0 2 8 (56046497182172) true = box21998_15_gram25_right := by decide +kernel

theorem box21998_15_gram47_run : box21998_15_gram23_right.bind (run row21998Orientation.signs 0 0x0) = box21998_15_gram23_right :=
  run_from_zero row21998Orientation.signs 0 box21998_15_gram23_right

def box21998_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram23_right 0 0 0 8 (187705735890370) false).map Grid.toRows)
def box21998_15_gram47_left : Option (Grid 12) := box21998_15_gram47_leftRows.map Grid.ofRows
theorem box21998_15_gram47_left_eq : splitChild? row21998Orientation.signs box21998_15_gram23_right 0 0 0 8 (187705735890370) false = box21998_15_gram47_left := by decide +kernel

def box21998_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram23_right 0 0 0 8 (187705735890370) true).map Grid.toRows)
def box21998_15_gram47_right : Option (Grid 12) := box21998_15_gram47_rightRows.map Grid.ofRows
theorem box21998_15_gram47_right_eq : splitChild? row21998Orientation.signs box21998_15_gram23_right 0 0 0 8 (187705735890370) true = box21998_15_gram47_right := by decide +kernel

def box21998_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram47_left.bind (run row21998Orientation.signs 4 0xb093908391808410))).map Grid.toRows)
def box21998_15_gram48_run0 : Option (Grid 12) := box21998_15_gram48_run0Rows.map Grid.ofRows
theorem box21998_15_gram48_run0_eq : (box21998_15_gram47_left.bind (run row21998Orientation.signs 4 0xb093908391808410)) = box21998_15_gram48_run0 := by decide +kernel

theorem box21998_15_gram48_run : box21998_15_gram47_left.bind (run row21998Orientation.signs 4 0xb093908391808410) = box21998_15_gram48_run0 :=
  box21998_15_gram48_run0_eq

def box21998_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram48_run0 0 0 2 8 (96102212746330) false).map Grid.toRows)
def box21998_15_gram48_left : Option (Grid 12) := box21998_15_gram48_leftRows.map Grid.ofRows
theorem box21998_15_gram48_left_eq : splitChild? row21998Orientation.signs box21998_15_gram48_run0 0 0 2 8 (96102212746330) false = box21998_15_gram48_left := by decide +kernel

def box21998_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram48_run0 0 0 2 8 (96102212746330) true).map Grid.toRows)
def box21998_15_gram48_right : Option (Grid 12) := box21998_15_gram48_rightRows.map Grid.ofRows
theorem box21998_15_gram48_right_eq : splitChild? row21998Orientation.signs box21998_15_gram48_run0 0 0 2 8 (96102212746330) true = box21998_15_gram48_right := by decide +kernel

def box21998_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram47_right.bind (run row21998Orientation.signs 1 0x9180))).map Grid.toRows)
def box21998_15_gram69_run0 : Option (Grid 12) := box21998_15_gram69_run0Rows.map Grid.ofRows
theorem box21998_15_gram69_run0_eq : (box21998_15_gram47_right.bind (run row21998Orientation.signs 1 0x9180)) = box21998_15_gram69_run0 := by decide +kernel

theorem box21998_15_gram69_run : box21998_15_gram47_right.bind (run row21998Orientation.signs 1 0x9180) = box21998_15_gram69_run0 :=
  box21998_15_gram69_run0_eq

def box21998_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram69_run0 0 0 2 8 (96102212746330) false).map Grid.toRows)
def box21998_15_gram69_left : Option (Grid 12) := box21998_15_gram69_leftRows.map Grid.ofRows
theorem box21998_15_gram69_left_eq : splitChild? row21998Orientation.signs box21998_15_gram69_run0 0 0 2 8 (96102212746330) false = box21998_15_gram69_left := by decide +kernel

def box21998_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram69_run0 0 0 2 8 (96102212746330) true).map Grid.toRows)
def box21998_15_gram69_right : Option (Grid 12) := box21998_15_gram69_rightRows.map Grid.ofRows
theorem box21998_15_gram69_right_eq : splitChild? row21998Orientation.signs box21998_15_gram69_run0 0 0 2 8 (96102212746330) true = box21998_15_gram69_right := by decide +kernel

def box21998_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram69_left.bind (run row21998Orientation.signs 5 0x71909783738270823280))).map Grid.toRows)
def box21998_15_gram70_run0 : Option (Grid 12) := box21998_15_gram70_run0Rows.map Grid.ofRows
theorem box21998_15_gram70_run0_eq : (box21998_15_gram69_left.bind (run row21998Orientation.signs 5 0x71909783738270823280)) = box21998_15_gram70_run0 := by decide +kernel

theorem box21998_15_gram70_run : box21998_15_gram69_left.bind (run row21998Orientation.signs 5 0x71909783738270823280) = box21998_15_gram70_run0 :=
  box21998_15_gram70_run0_eq

def box21998_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram70_run0 0 0 0 8 (198702296769904) false).map Grid.toRows)
def box21998_15_gram70_left : Option (Grid 12) := box21998_15_gram70_leftRows.map Grid.ofRows
theorem box21998_15_gram70_left_eq : splitChild? row21998Orientation.signs box21998_15_gram70_run0 0 0 0 8 (198702296769904) false = box21998_15_gram70_left := by decide +kernel

def box21998_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram70_run0 0 0 0 8 (198702296769904) true).map Grid.toRows)
def box21998_15_gram70_right : Option (Grid 12) := box21998_15_gram70_rightRows.map Grid.ofRows
theorem box21998_15_gram70_right_eq : splitChild? row21998Orientation.signs box21998_15_gram70_run0 0 0 0 8 (198702296769904) true = box21998_15_gram70_right := by decide +kernel

def box21998_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram70_right.bind (run row21998Orientation.signs 8 0x76919781719061909130908382308410))).map Grid.toRows)
def box21998_15_gram84_run0 : Option (Grid 12) := box21998_15_gram84_run0Rows.map Grid.ofRows
theorem box21998_15_gram84_run0_eq : (box21998_15_gram70_right.bind (run row21998Orientation.signs 8 0x76919781719061909130908382308410)) = box21998_15_gram84_run0 := by decide +kernel

theorem box21998_15_gram84_run : box21998_15_gram70_right.bind (run row21998Orientation.signs 8 0x76919781719061909130908382308410) = box21998_15_gram84_run0 :=
  box21998_15_gram84_run0_eq

def box21998_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram84_run0 0 0 2 8 (90702170482502) false).map Grid.toRows)
def box21998_15_gram84_left : Option (Grid 12) := box21998_15_gram84_leftRows.map Grid.ofRows
theorem box21998_15_gram84_left_eq : splitChild? row21998Orientation.signs box21998_15_gram84_run0 0 0 2 8 (90702170482502) false = box21998_15_gram84_left := by decide +kernel

def box21998_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram84_run0 0 0 2 8 (90702170482502) true).map Grid.toRows)
def box21998_15_gram84_right : Option (Grid 12) := box21998_15_gram84_rightRows.map Grid.ofRows
theorem box21998_15_gram84_right_eq : splitChild? row21998Orientation.signs box21998_15_gram84_run0 0 0 2 8 (90702170482502) true = box21998_15_gram84_right := by decide +kernel

theorem box21998_15_gram93_run : box21998_15_gram69_right.bind (run row21998Orientation.signs 0 0x0) = box21998_15_gram69_right :=
  run_from_zero row21998Orientation.signs 0 box21998_15_gram69_right

def box21998_15_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram69_right 0 0 0 8 (198702296769904) false).map Grid.toRows)
def box21998_15_gram93_left : Option (Grid 12) := box21998_15_gram93_leftRows.map Grid.ofRows
theorem box21998_15_gram93_left_eq : splitChild? row21998Orientation.signs box21998_15_gram69_right 0 0 0 8 (198702296769904) false = box21998_15_gram93_left := by decide +kernel

def box21998_15_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram69_right 0 0 0 8 (198702296769904) true).map Grid.toRows)
def box21998_15_gram93_right : Option (Grid 12) := box21998_15_gram93_rightRows.map Grid.ofRows
theorem box21998_15_gram93_right_eq : splitChild? row21998Orientation.signs box21998_15_gram69_right 0 0 0 8 (198702296769904) true = box21998_15_gram93_right := by decide +kernel

def box21998_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram93_right.bind (run row21998Orientation.signs 12 0x769197817190978171906190913090837182708281308410))).map Grid.toRows)
def box21998_15_gram105_run0 : Option (Grid 12) := box21998_15_gram105_run0Rows.map Grid.ofRows
theorem box21998_15_gram105_run0_eq : (box21998_15_gram93_right.bind (run row21998Orientation.signs 12 0x769197817190978171906190913090837182708281308410)) = box21998_15_gram105_run0 := by decide +kernel

theorem box21998_15_gram105_run : box21998_15_gram93_right.bind (run row21998Orientation.signs 12 0x769197817190978171906190913090837182708281308410) = box21998_15_gram105_run0 :=
  box21998_15_gram105_run0_eq

def box21998_15_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram105_run0 0 0 2 8 (106116141637369) false).map Grid.toRows)
def box21998_15_gram105_left : Option (Grid 12) := box21998_15_gram105_leftRows.map Grid.ofRows
theorem box21998_15_gram105_left_eq : splitChild? row21998Orientation.signs box21998_15_gram105_run0 0 0 2 8 (106116141637369) false = box21998_15_gram105_left := by decide +kernel

def box21998_15_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram105_run0 0 0 2 8 (106116141637369) true).map Grid.toRows)
def box21998_15_gram105_right : Option (Grid 12) := box21998_15_gram105_rightRows.map Grid.ofRows
theorem box21998_15_gram105_right_eq : splitChild? row21998Orientation.signs box21998_15_gram105_run0 0 0 2 8 (106116141637369) true = box21998_15_gram105_right := by decide +kernel

def box21998_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram105_left.bind (run row21998Orientation.signs 2 0xb2533280))).map Grid.toRows)
def box21998_15_gram106_run0 : Option (Grid 12) := box21998_15_gram106_run0Rows.map Grid.ofRows
theorem box21998_15_gram106_run0_eq : (box21998_15_gram105_left.bind (run row21998Orientation.signs 2 0xb2533280)) = box21998_15_gram106_run0 := by decide +kernel

theorem box21998_15_gram106_run : box21998_15_gram105_left.bind (run row21998Orientation.signs 2 0xb2533280) = box21998_15_gram106_run0 :=
  box21998_15_gram106_run0_eq

def box21998_15_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram106_run0 0 0 0 8 (204200577209671) false).map Grid.toRows)
def box21998_15_gram106_left : Option (Grid 12) := box21998_15_gram106_leftRows.map Grid.ofRows
theorem box21998_15_gram106_left_eq : splitChild? row21998Orientation.signs box21998_15_gram106_run0 0 0 0 8 (204200577209671) false = box21998_15_gram106_left := by decide +kernel

def box21998_15_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram106_run0 0 0 0 8 (204200577209671) true).map Grid.toRows)
def box21998_15_gram106_right : Option (Grid 12) := box21998_15_gram106_rightRows.map Grid.ofRows
theorem box21998_15_gram106_right_eq : splitChild? row21998Orientation.signs box21998_15_gram106_run0 0 0 0 8 (204200577209671) true = box21998_15_gram106_right := by decide +kernel

theorem box21998_15_gram126_run : box21998_15_gram2_right.bind (run row21998Orientation.signs 0 0x0) = box21998_15_gram2_right :=
  run_from_zero row21998Orientation.signs 0 box21998_15_gram2_right

def box21998_15_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram2_right 0 0 0 8 (165712614131302) false).map Grid.toRows)
def box21998_15_gram126_left : Option (Grid 12) := box21998_15_gram126_leftRows.map Grid.ofRows
theorem box21998_15_gram126_left_eq : splitChild? row21998Orientation.signs box21998_15_gram2_right 0 0 0 8 (165712614131302) false = box21998_15_gram126_left := by decide +kernel

def box21998_15_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram2_right 0 0 0 8 (165712614131302) true).map Grid.toRows)
def box21998_15_gram126_right : Option (Grid 12) := box21998_15_gram126_rightRows.map Grid.ofRows
theorem box21998_15_gram126_right_eq : splitChild? row21998Orientation.signs box21998_15_gram2_right 0 0 0 8 (165712614131302) true = box21998_15_gram126_right := by decide +kernel

theorem box21998_15_gram128_run : box21998_15_gram126_right.bind (run row21998Orientation.signs 0 0x0) = box21998_15_gram126_right :=
  run_from_zero row21998Orientation.signs 0 box21998_15_gram126_right

def box21998_15_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram126_right 0 0 2 8 (159256919815812) false).map Grid.toRows)
def box21998_15_gram128_left : Option (Grid 12) := box21998_15_gram128_leftRows.map Grid.ofRows
theorem box21998_15_gram128_left_eq : splitChild? row21998Orientation.signs box21998_15_gram126_right 0 0 2 8 (159256919815812) false = box21998_15_gram128_left := by decide +kernel

def box21998_15_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram126_right 0 0 2 8 (159256919815812) true).map Grid.toRows)
def box21998_15_gram128_right : Option (Grid 12) := box21998_15_gram128_rightRows.map Grid.ofRows
theorem box21998_15_gram128_right_eq : splitChild? row21998Orientation.signs box21998_15_gram126_right 0 0 2 8 (159256919815812) true = box21998_15_gram128_right := by decide +kernel

def box21998_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram128_left.bind (run row21998Orientation.signs 1 0x7120))).map Grid.toRows)
def box21998_15_gram129_run0 : Option (Grid 12) := box21998_15_gram129_run0Rows.map Grid.ofRows
theorem box21998_15_gram129_run0_eq : (box21998_15_gram128_left.bind (run row21998Orientation.signs 1 0x7120)) = box21998_15_gram129_run0 := by decide +kernel

theorem box21998_15_gram129_run : box21998_15_gram128_left.bind (run row21998Orientation.signs 1 0x7120) = box21998_15_gram129_run0 :=
  box21998_15_gram129_run0_eq

def box21998_15_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram129_run0 0 0 0 8 (187705735890370) false).map Grid.toRows)
def box21998_15_gram129_left : Option (Grid 12) := box21998_15_gram129_leftRows.map Grid.ofRows
theorem box21998_15_gram129_left_eq : splitChild? row21998Orientation.signs box21998_15_gram129_run0 0 0 0 8 (187705735890370) false = box21998_15_gram129_left := by decide +kernel

def box21998_15_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram129_run0 0 0 0 8 (187705735890370) true).map Grid.toRows)
def box21998_15_gram129_right : Option (Grid 12) := box21998_15_gram129_rightRows.map Grid.ofRows
theorem box21998_15_gram129_right_eq : splitChild? row21998Orientation.signs box21998_15_gram129_run0 0 0 0 8 (187705735890370) true = box21998_15_gram129_right := by decide +kernel

def box21998_15_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram129_right.bind (run row21998Orientation.signs 5 0x91309083918081308410))).map Grid.toRows)
def box21998_15_gram135_run0 : Option (Grid 12) := box21998_15_gram135_run0Rows.map Grid.ofRows
theorem box21998_15_gram135_run0_eq : (box21998_15_gram129_right.bind (run row21998Orientation.signs 5 0x91309083918081308410)) = box21998_15_gram135_run0 := by decide +kernel

theorem box21998_15_gram135_run : box21998_15_gram129_right.bind (run row21998Orientation.signs 5 0x91309083918081308410) = box21998_15_gram135_run0 :=
  box21998_15_gram135_run0_eq

def box21998_15_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram135_run0 0 0 2 8 (137693495172110) false).map Grid.toRows)
def box21998_15_gram135_left : Option (Grid 12) := box21998_15_gram135_leftRows.map Grid.ofRows
theorem box21998_15_gram135_left_eq : splitChild? row21998Orientation.signs box21998_15_gram135_run0 0 0 2 8 (137693495172110) false = box21998_15_gram135_left := by decide +kernel

def box21998_15_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram135_run0 0 0 2 8 (137693495172110) true).map Grid.toRows)
def box21998_15_gram135_right : Option (Grid 12) := box21998_15_gram135_rightRows.map Grid.ofRows
theorem box21998_15_gram135_right_eq : splitChild? row21998Orientation.signs box21998_15_gram135_run0 0 0 2 8 (137693495172110) true = box21998_15_gram135_right := by decide +kernel

theorem box21998_15_gram136_run : box21998_15_gram135_left.bind (run row21998Orientation.signs 0 0x0) = box21998_15_gram135_left :=
  run_from_zero row21998Orientation.signs 0 box21998_15_gram135_left

def box21998_15_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram135_left 0 0 0 8 (198702296769904) false).map Grid.toRows)
def box21998_15_gram136_left : Option (Grid 12) := box21998_15_gram136_leftRows.map Grid.ofRows
theorem box21998_15_gram136_left_eq : splitChild? row21998Orientation.signs box21998_15_gram135_left 0 0 0 8 (198702296769904) false = box21998_15_gram136_left := by decide +kernel

def box21998_15_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram135_left 0 0 0 8 (198702296769904) true).map Grid.toRows)
def box21998_15_gram136_right : Option (Grid 12) := box21998_15_gram136_rightRows.map Grid.ofRows
theorem box21998_15_gram136_right_eq : splitChild? row21998Orientation.signs box21998_15_gram135_left 0 0 0 8 (198702296769904) true = box21998_15_gram136_right := by decide +kernel

def box21998_15_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram136_right.bind (run row21998Orientation.signs 7 0x4391619091309083215332808130))).map Grid.toRows)
def box21998_15_gram148_run0 : Option (Grid 12) := box21998_15_gram148_run0Rows.map Grid.ofRows
theorem box21998_15_gram148_run0_eq : (box21998_15_gram136_right.bind (run row21998Orientation.signs 7 0x4391619091309083215332808130)) = box21998_15_gram148_run0 := by decide +kernel

theorem box21998_15_gram148_run : box21998_15_gram136_right.bind (run row21998Orientation.signs 7 0x4391619091309083215332808130) = box21998_15_gram148_run0 :=
  box21998_15_gram148_run0_eq

def box21998_15_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram148_run0 0 0 2 8 (126911782850259) false).map Grid.toRows)
def box21998_15_gram148_left : Option (Grid 12) := box21998_15_gram148_leftRows.map Grid.ofRows
theorem box21998_15_gram148_left_eq : splitChild? row21998Orientation.signs box21998_15_gram148_run0 0 0 2 8 (126911782850259) false = box21998_15_gram148_left := by decide +kernel

def box21998_15_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram148_run0 0 0 2 8 (126911782850259) true).map Grid.toRows)
def box21998_15_gram148_right : Option (Grid 12) := box21998_15_gram148_rightRows.map Grid.ofRows
theorem box21998_15_gram148_right_eq : splitChild? row21998Orientation.signs box21998_15_gram148_run0 0 0 2 8 (126911782850259) true = box21998_15_gram148_right := by decide +kernel

def box21998_15_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram148_left.bind (run row21998Orientation.signs 6 0x719097817190718570828532))).map Grid.toRows)
def box21998_15_gram149_run0 : Option (Grid 12) := box21998_15_gram149_run0Rows.map Grid.ofRows
theorem box21998_15_gram149_run0_eq : (box21998_15_gram148_left.bind (run row21998Orientation.signs 6 0x719097817190718570828532)) = box21998_15_gram149_run0 := by decide +kernel

theorem box21998_15_gram149_run : box21998_15_gram148_left.bind (run row21998Orientation.signs 6 0x719097817190718570828532) = box21998_15_gram149_run0 :=
  box21998_15_gram149_run0_eq

def box21998_15_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram149_run0 0 0 0 8 (204200577209671) false).map Grid.toRows)
def box21998_15_gram149_left : Option (Grid 12) := box21998_15_gram149_leftRows.map Grid.ofRows
theorem box21998_15_gram149_left_eq : splitChild? row21998Orientation.signs box21998_15_gram149_run0 0 0 0 8 (204200577209671) false = box21998_15_gram149_left := by decide +kernel

def box21998_15_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram149_run0 0 0 0 8 (204200577209671) true).map Grid.toRows)
def box21998_15_gram149_right : Option (Grid 12) := box21998_15_gram149_rightRows.map Grid.ofRows
theorem box21998_15_gram149_right_eq : splitChild? row21998Orientation.signs box21998_15_gram149_run0 0 0 0 8 (204200577209671) true = box21998_15_gram149_right := by decide +kernel

def box21998_15_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram148_right.bind (run row21998Orientation.signs 12 0xa9419460b832b25353212190718521859281852132802180))).map Grid.toRows)
def box21998_15_gram162_run0 : Option (Grid 12) := box21998_15_gram162_run0Rows.map Grid.ofRows
theorem box21998_15_gram162_run0_eq : (box21998_15_gram148_right.bind (run row21998Orientation.signs 12 0xa9419460b832b25353212190718521859281852132802180)) = box21998_15_gram162_run0 := by decide +kernel

theorem box21998_15_gram162_run : box21998_15_gram148_right.bind (run row21998Orientation.signs 12 0xa9419460b832b25353212190718521859281852132802180) = box21998_15_gram162_run0 :=
  box21998_15_gram162_run0_eq

def box21998_15_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram162_run0 0 0 0 8 (204200577209671) false).map Grid.toRows)
def box21998_15_gram162_left : Option (Grid 12) := box21998_15_gram162_leftRows.map Grid.ofRows
theorem box21998_15_gram162_left_eq : splitChild? row21998Orientation.signs box21998_15_gram162_run0 0 0 0 8 (204200577209671) false = box21998_15_gram162_left := by decide +kernel

def box21998_15_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram162_run0 0 0 0 8 (204200577209671) true).map Grid.toRows)
def box21998_15_gram162_right : Option (Grid 12) := box21998_15_gram162_rightRows.map Grid.ofRows
theorem box21998_15_gram162_right_eq : splitChild? row21998Orientation.signs box21998_15_gram162_run0 0 0 0 8 (204200577209671) true = box21998_15_gram162_right := by decide +kernel

def box21998_15_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram162_right.bind (run row21998Orientation.signs 32 0xa197a097a9b2a287b051a841b198a197a9b28491b85194609510b198a287b25340915381b851a8418521502121909460b198a1974091928194604091978171902190946071857532869176918491409197819281b851a9417190619097809460b1987185218591839083b4927382708284313280218081308410))).map Grid.toRows)
def box21998_15_gram168_run0 : Option (Grid 12) := box21998_15_gram168_run0Rows.map Grid.ofRows
theorem box21998_15_gram168_run0_eq : (box21998_15_gram162_right.bind (run row21998Orientation.signs 32 0xa197a097a9b2a287b051a841b198a197a9b28491b85194609510b198a287b25340915381b851a8418521502121909460b198a1974091928194604091978171902190946071857532869176918491409197819281b851a9417190619097809460b1987185218591839083b4927382708284313280218081308410)) = box21998_15_gram168_run0 := by decide +kernel

def box21998_15_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram168_run0.bind (run row21998Orientation.signs 29 0xa197a097a9b2a287b051a841b198a197a9b28491b85194609510b198a287b25340915381b851a8418521502121909460b198a197409192819460))).map Grid.toRows)
def box21998_15_gram168_run32 : Option (Grid 12) := box21998_15_gram168_run32Rows.map Grid.ofRows
theorem box21998_15_gram168_run32_eq : (box21998_15_gram168_run0.bind (run row21998Orientation.signs 29 0xa197a097a9b2a287b051a841b198a197a9b28491b85194609510b198a287b25340915381b851a8418521502121909460b198a197409192819460)) = box21998_15_gram168_run32 := by decide +kernel

theorem box21998_15_gram168_run : box21998_15_gram162_right.bind (run row21998Orientation.signs 61 0xa197a097a9b2a287b051a841b198a197a9b28491b85194609510b198a287b25340915381b851a8418521502121909460b198a1974091928194604091978171902190946071857532869176918491409197819281b851a9417190619097809460b1987185218591839083b4927382708284313280218081308410) = box21998_15_gram168_run32 :=
  run_from_eq row21998Orientation.signs 32 29 0xa197a097a9b2a287b051a841b198a197a9b28491b85194609510b198a287b25340915381b851a8418521502121909460b198a1974091928194604091978171902190946071857532869176918491409197819281b851a9417190619097809460b1987185218591839083b4927382708284313280218081308410 box21998_15_gram168_run0_eq (box21998_15_gram168_run32_eq)

def box21998_15_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram168_run32 0 0 2 8 (132302639011184) false).map Grid.toRows)
def box21998_15_gram168_left : Option (Grid 12) := box21998_15_gram168_leftRows.map Grid.ofRows
theorem box21998_15_gram168_left_eq : splitChild? row21998Orientation.signs box21998_15_gram168_run32 0 0 2 8 (132302639011184) false = box21998_15_gram168_left := by decide +kernel

def box21998_15_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram168_run32 0 0 2 8 (132302639011184) true).map Grid.toRows)
def box21998_15_gram168_right : Option (Grid 12) := box21998_15_gram168_rightRows.map Grid.ofRows
theorem box21998_15_gram168_right_eq : splitChild? row21998Orientation.signs box21998_15_gram168_run32 0 0 2 8 (132302639011184) true = box21998_15_gram168_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
