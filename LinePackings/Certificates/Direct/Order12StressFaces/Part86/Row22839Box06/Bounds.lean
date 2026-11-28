module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22839 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22839_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22839Pattern row22839Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box22839_6_start : Option (Grid 12) := box22839_6_startRows.map Grid.ofRows
theorem box22839_6_start_eq : (some (angleStart row22839Pattern row22839Cuts (206004498580110, 206373934487043))) = box22839_6_start := by decide +kernel

def box22839_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_start.bind (run row22839Orientation.signs 10 0x98a3a39898a3b8a9a09385715371735185316490))).map Grid.toRows)
def box22839_6_gram0_run0 : Option (Grid 12) := box22839_6_gram0_run0Rows.map Grid.ofRows
theorem box22839_6_gram0_run0_eq : (box22839_6_start.bind (run row22839Orientation.signs 10 0x98a3a39898a3b8a9a09385715371735185316490)) = box22839_6_gram0_run0 := by decide +kernel

theorem box22839_6_gram0_run : box22839_6_start.bind (run row22839Orientation.signs 10 0x98a3a39898a3b8a9a09385715371735185316490) = box22839_6_gram0_run0 :=
  box22839_6_gram0_run0_eq

def box22839_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram0_run0 0 0 4 5 (115447380884958) false).map Grid.toRows)
def box22839_6_gram0_left : Option (Grid 12) := box22839_6_gram0_leftRows.map Grid.ofRows
theorem box22839_6_gram0_left_eq : splitChild? row22839Orientation.signs box22839_6_gram0_run0 0 0 4 5 (115447380884958) false = box22839_6_gram0_left := by decide +kernel

def box22839_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram0_run0 0 0 4 5 (115447380884958) true).map Grid.toRows)
def box22839_6_gram0_right : Option (Grid 12) := box22839_6_gram0_rightRows.map Grid.ofRows
theorem box22839_6_gram0_right_eq : splitChild? row22839Orientation.signs box22839_6_gram0_run0 0 0 4 5 (115447380884958) true = box22839_6_gram0_right := by decide +kernel

def box22839_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram0_right.bind (run row22839Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box22839_6_gram30_run0 : Option (Grid 12) := box22839_6_gram30_run0Rows.map Grid.ofRows
theorem box22839_6_gram30_run0_eq : (box22839_6_gram0_right.bind (run row22839Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box22839_6_gram30_run0 := by decide +kernel

theorem box22839_6_gram30_run : box22839_6_gram0_right.bind (run row22839Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box22839_6_gram30_run0 :=
  box22839_6_gram30_run0_eq

def box22839_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram30_run0 0 0 4 5 (160910657686000) false).map Grid.toRows)
def box22839_6_gram30_left : Option (Grid 12) := box22839_6_gram30_leftRows.map Grid.ofRows
theorem box22839_6_gram30_left_eq : splitChild? row22839Orientation.signs box22839_6_gram30_run0 0 0 4 5 (160910657686000) false = box22839_6_gram30_left := by decide +kernel

def box22839_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram30_run0 0 0 4 5 (160910657686000) true).map Grid.toRows)
def box22839_6_gram30_right : Option (Grid 12) := box22839_6_gram30_rightRows.map Grid.ofRows
theorem box22839_6_gram30_right_eq : splitChild? row22839Orientation.signs box22839_6_gram30_run0 0 0 4 5 (160910657686000) true = box22839_6_gram30_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
