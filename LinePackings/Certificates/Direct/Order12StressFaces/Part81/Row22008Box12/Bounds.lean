module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22008 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22008_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22008Pattern row22008Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box22008_12_start : Option (Grid 12) := box22008_12_startRows.map Grid.ofRows
theorem box22008_12_start_eq : (some (angleStart row22008Pattern row22008Cuts (208959985835573, 209329421742506))) = box22008_12_start := by decide +kernel

def box22008_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_start.bind (run row22008Orientation.signs 13 0x2153805150212130321021532130321073852185658121303210))).map Grid.toRows)
def box22008_12_gram0_run0 : Option (Grid 12) := box22008_12_gram0_run0Rows.map Grid.ofRows
theorem box22008_12_gram0_run0_eq : (box22008_12_start.bind (run row22008Orientation.signs 13 0x2153805150212130321021532130321073852185658121303210)) = box22008_12_gram0_run0 := by decide +kernel

theorem box22008_12_gram0_run : box22008_12_start.bind (run row22008Orientation.signs 13 0x2153805150212130321021532130321073852185658121303210) = box22008_12_gram0_run0 :=
  box22008_12_gram0_run0_eq

def box22008_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram0_run0 0 0 1 11 (112722486262782) false).map Grid.toRows)
def box22008_12_gram0_left : Option (Grid 12) := box22008_12_gram0_leftRows.map Grid.ofRows
theorem box22008_12_gram0_left_eq : splitChild? row22008Orientation.signs box22008_12_gram0_run0 0 0 1 11 (112722486262782) false = box22008_12_gram0_left := by decide +kernel

def box22008_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram0_run0 0 0 1 11 (112722486262782) true).map Grid.toRows)
def box22008_12_gram0_right : Option (Grid 12) := box22008_12_gram0_rightRows.map Grid.ofRows
theorem box22008_12_gram0_right_eq : splitChild? row22008Orientation.signs box22008_12_gram0_run0 0 0 1 11 (112722486262782) true = box22008_12_gram0_right := by decide +kernel

def box22008_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram0_left.bind (run row22008Orientation.signs 3 0x213021533210))).map Grid.toRows)
def box22008_12_gram1_run0 : Option (Grid 12) := box22008_12_gram1_run0Rows.map Grid.ofRows
theorem box22008_12_gram1_run0_eq : (box22008_12_gram0_left.bind (run row22008Orientation.signs 3 0x213021533210)) = box22008_12_gram1_run0 := by decide +kernel

theorem box22008_12_gram1_run : box22008_12_gram0_left.bind (run row22008Orientation.signs 3 0x213021533210) = box22008_12_gram1_run0 :=
  box22008_12_gram1_run0_eq

def box22008_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram1_run0 0 0 3 11 (-133202044065257) false).map Grid.toRows)
def box22008_12_gram1_left : Option (Grid 12) := box22008_12_gram1_leftRows.map Grid.ofRows
theorem box22008_12_gram1_left_eq : splitChild? row22008Orientation.signs box22008_12_gram1_run0 0 0 3 11 (-133202044065257) false = box22008_12_gram1_left := by decide +kernel

def box22008_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram1_run0 0 0 3 11 (-133202044065257) true).map Grid.toRows)
def box22008_12_gram1_right : Option (Grid 12) := box22008_12_gram1_rightRows.map Grid.ofRows
theorem box22008_12_gram1_right_eq : splitChild? row22008Orientation.signs box22008_12_gram1_run0 0 0 3 11 (-133202044065257) true = box22008_12_gram1_right := by decide +kernel

def box22008_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram1_right.bind (run row22008Orientation.signs 4 0x7120b39773b973b8))).map Grid.toRows)
def box22008_12_gram27_run0 : Option (Grid 12) := box22008_12_gram27_run0Rows.map Grid.ofRows
theorem box22008_12_gram27_run0_eq : (box22008_12_gram1_right.bind (run row22008Orientation.signs 4 0x7120b39773b973b8)) = box22008_12_gram27_run0 := by decide +kernel

theorem box22008_12_gram27_run : box22008_12_gram1_right.bind (run row22008Orientation.signs 4 0x7120b39773b973b8) = box22008_12_gram27_run0 :=
  box22008_12_gram27_run0_eq

def box22008_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram27_run0 0 0 1 11 (70750424260746) false).map Grid.toRows)
def box22008_12_gram27_left : Option (Grid 12) := box22008_12_gram27_leftRows.map Grid.ofRows
theorem box22008_12_gram27_left_eq : splitChild? row22008Orientation.signs box22008_12_gram27_run0 0 0 1 11 (70750424260746) false = box22008_12_gram27_left := by decide +kernel

def box22008_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram27_run0 0 0 1 11 (70750424260746) true).map Grid.toRows)
def box22008_12_gram27_right : Option (Grid 12) := box22008_12_gram27_rightRows.map Grid.ofRows
theorem box22008_12_gram27_right_eq : splitChild? row22008Orientation.signs box22008_12_gram27_run0 0 0 1 11 (70750424260746) true = box22008_12_gram27_right := by decide +kernel

def box22008_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram27_right.bind (run row22008Orientation.signs 2 0x71b871b5))).map Grid.toRows)
def box22008_12_gram43_run0 : Option (Grid 12) := box22008_12_gram43_run0Rows.map Grid.ofRows
theorem box22008_12_gram43_run0_eq : (box22008_12_gram27_right.bind (run row22008Orientation.signs 2 0x71b871b5)) = box22008_12_gram43_run0 := by decide +kernel

theorem box22008_12_gram43_run : box22008_12_gram27_right.bind (run row22008Orientation.signs 2 0x71b871b5) = box22008_12_gram43_run0 :=
  box22008_12_gram43_run0_eq

def box22008_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram43_run0 0 0 3 11 (-99721014603215) false).map Grid.toRows)
def box22008_12_gram43_left : Option (Grid 12) := box22008_12_gram43_leftRows.map Grid.ofRows
theorem box22008_12_gram43_left_eq : splitChild? row22008Orientation.signs box22008_12_gram43_run0 0 0 3 11 (-99721014603215) false = box22008_12_gram43_left := by decide +kernel

def box22008_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram43_run0 0 0 3 11 (-99721014603215) true).map Grid.toRows)
def box22008_12_gram43_right : Option (Grid 12) := box22008_12_gram43_rightRows.map Grid.ofRows
theorem box22008_12_gram43_right_eq : splitChild? row22008Orientation.signs box22008_12_gram43_run0 0 0 3 11 (-99721014603215) true = box22008_12_gram43_right := by decide +kernel

def box22008_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram43_left.bind (run row22008Orientation.signs 1 0xa3b8))).map Grid.toRows)
def box22008_12_gram44_run0 : Option (Grid 12) := box22008_12_gram44_run0Rows.map Grid.ofRows
theorem box22008_12_gram44_run0_eq : (box22008_12_gram43_left.bind (run row22008Orientation.signs 1 0xa3b8)) = box22008_12_gram44_run0 := by decide +kernel

theorem box22008_12_gram44_run : box22008_12_gram43_left.bind (run row22008Orientation.signs 1 0xa3b8) = box22008_12_gram44_run0 :=
  box22008_12_gram44_run0_eq

def box22008_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram44_run0 0 0 1 11 (91736455261764) false).map Grid.toRows)
def box22008_12_gram44_left : Option (Grid 12) := box22008_12_gram44_leftRows.map Grid.ofRows
theorem box22008_12_gram44_left_eq : splitChild? row22008Orientation.signs box22008_12_gram44_run0 0 0 1 11 (91736455261764) false = box22008_12_gram44_left := by decide +kernel

def box22008_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram44_run0 0 0 1 11 (91736455261764) true).map Grid.toRows)
def box22008_12_gram44_right : Option (Grid 12) := box22008_12_gram44_rightRows.map Grid.ofRows
theorem box22008_12_gram44_right_eq : splitChild? row22008Orientation.signs box22008_12_gram44_run0 0 0 1 11 (91736455261764) true = box22008_12_gram44_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
